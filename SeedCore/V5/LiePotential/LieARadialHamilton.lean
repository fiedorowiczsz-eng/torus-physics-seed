import SeedCore.V5.LiePotential.LieARadialFlow

/-!
# Wariacja z zachowaniem amplitudy radialnej jako zmiennej

Osadzenie ma teraz postać liniową, gdyż dopuszczamy niezależne φ i p.
Rzut do składowych rzeczywistych jest sprzężony z osadzeniem względem
formy symplektycznej. Pozwala to odróżnić ruch ograniczony od pełnego
również dla dubletu, który nie jest punktem stałym żadnej wybranej symetrii.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (isoDeriv_vector)

variable {n : Fin 3 → ℕ} {u : SeedPair}

def radialIn (u : SeedPair) : Radial n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := radialLift u
      map_add' := by
        intro X Y
        have ha (A B : LinkArray n) : paint u (A+B) = paint u A + paint u B :=
          funext fun a => funext fun x => add_smul (A a x) (B a x) (fromSeed u)
        have hb (f g : Sites n → ℝ) : paintSite u (f+g) = paintSite u f + paintSite u g :=
          funext fun x => add_smul (f x) (g x) (fromSeed u)
        simp only [radialLift, state, Prod.fst_add, Prod.snd_add, ha, hb, neg_add]
        rfl
      map_smul' := by
        intro r X
        have hn (B : Electric n) : -(r • B) = r • (-B) := (_root_.smul_neg r B).symm
        have ha (A : LinkArray n) : paint u (r • A) = r • paint u A :=
          funext fun a => funext fun x => (smul_smul r (A a x) (fromSeed u)).symm
        have hb (f : Sites n → ℝ) : paintSite u (r • f) = r • paintSite u f :=
          funext fun x => (smul_smul r (f x) (fromSeed u)).symm
        simp only [radialLift, state, Prod.smul_fst, Prod.smul_snd, ha, hb, hn,
          RingHom.id_apply]
        rfl }

def radialOut (u : SeedPair) : Space n →L[ℝ] Radial n :=
  LinearMap.toContinuousLinearMap
    { toFun := readRadial u
      map_add' := by
        intro X Y
        have ha (A B : Electric n) : component (seedField u) (A+B) =
            component (seedField u) A + component (seedField u) B :=
          funext fun a => funext fun x =>
            trPair_add_left (A a x).val (B a x).val (fromSeed u).val
        have hb (f g : Scalar n) : readSite u (f+g) = readSite u f + readSite u g :=
          funext fun x => trPair_add_left (f x).val (g x).val (fromSeed u).val
        simp only [readRadial, readAxis, electric, Prod.fst_add, Prod.snd_add, neg_add, ha, hb]
        rfl
      map_smul' := by
        intro r X
        have hn (B : Electric n) : -(r • B) = r • (-B) := (_root_.smul_neg r B).symm
        have ha (A : Electric n) : component (seedField u) (r • A) =
            r • component (seedField u) A :=
          funext fun a => funext fun x => trPair_smul_left (A a x).val (fromSeed u).val r
        have hb (f : Scalar n) : readSite u (r • f) = r • readSite u f :=
          funext fun x => trPair_smul_left (f x).val (fromSeed u).val r
        simp only [readRadial, readAxis, electric, Prod.smul_fst, Prod.smul_snd, hn,
          ha, hb, RingHom.id_apply]
        rfl }

theorem radial_inverse (hu : normSq u = 1) (s : Radial n) : radialOut u (radialIn u s) = s :=
  readRadial_lift hu s

def projectMom (u : SeedPair) (p : Mom n) : Mom n :=
  (paint u (component (seedField u) p.1), paintSite u (readSite u p.2))

theorem radial_project (u : SeedPair) (s : Space n) :
    radialIn u (radialOut u s) = ((projectMom u s.1.1,s.1.2),projectMom u s.2) := by
  have he : component (seedField u) (-s.2.1) = -component (seedField u) s.2.1 := by
    funext a x
    simp [component, trPair, neg_div]
  change radialLift u (readRadial u s) = _
  rw [radialLift, readRadial, readAxis, electric, he, paint_neg]
  simp only [state, projectMom, neg_neg]

theorem metric_project (hu : normSq u = 1) (p : Mom n) (A : LinkArray n) (f : Sites n → ℝ) :
    metric (projectMom u p) (paint u A,paintSite u f) = metric p (paint u A,paintSite u f) := by
  simp only [metric_apply, momentumForm, projectMom, component, readSite, seedField, paint,
    paintSite, Submodule.coe_smul, trPair_smul, trPair_smul_left, seed_length hu, mul_one]

theorem symp_project (hu : normSq u = 1) (X : Space n) (Y : Radial n) :
    symp (radialIn u (radialOut u X)) (radialIn u Y) = symp X (radialIn u Y) := by
  rw [radial_project]
  change symp _ (radialLift u Y) = symp X (radialLift u Y)
  simp only [symp,radialLift,state,← paint_neg,metric_project hu]

def radialArea (u : SeedPair) (X Y : Radial n) : ℝ := symp (radialIn u X) (radialIn u Y)

theorem radialArea_ext (hu : normSq u = 1) {X Y : Radial n}
    (h : ∀ Z, radialArea u X Z = radialArea u Y Z) : X = Y := by
  apply Function.LeftInverse.injective (radial_inverse hu)
  apply symp_nondegenerate
  intro Z
  rw [symp_skew, ← symp_project hu Z X, symp_skew (radialIn u Y) Z, ← symp_project hu Z Y,
    symp_skew _ (radialIn u X), symp_skew _ (radialIn u Y)]
  exact congrArg (fun r : ℝ => - -r) (h (radialOut u Z))

variable [∀ a, NeZero (n a)] {c : Couplings} {q : ℝ}

def radialEnergy (c : Couplings) (u : SeedPair) (q : ℝ) (s : Radial n) : ℝ :=
  energy c q (radialIn u s)

def radialVector (c : Couplings) (u : SeedPair) (q : ℝ) (s : Radial n) : Radial n :=
  radialOut u (vector c q (radialIn u s))

theorem radialVector_smooth (c : Couplings) (u : SeedPair) (q : ℝ) :
    ContDiff ℝ 1 (radialVector (n := n) c u q) :=
  (radialOut u).contDiff.comp ((vector_smooth c q).comp (radialIn u).contDiff)

theorem radialEnergy_rate (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    {z : ℝ → Radial n} {Y : Radial n} {t : ℝ} (hd : HasDerivAt z Y t) :
    HasDerivAt (fun a => radialEnergy c u q (z a)) (radialArea u (radialVector c u q (z t)) Y) t := by
  rw [radialArea,radialVector,symp_project hu]
  exact energy_rate c q ((radialIn u).hasFDerivAt.comp_hasDerivAt t hd)

def RadialHamilton (c : Couplings) (u : SeedPair) (q : ℝ) (s X : Radial n) : Prop :=
  ∀ Y : Radial n, HasDerivAt (fun a : ℝ => radialEnergy c u q (s + a • Y)) (radialArea u X Y) 0

theorem radialHamilton_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s X : Radial n) :
    RadialHamilton c u q s X ↔ X = radialVector c u q s := by
  have he : RadialHamilton c u q s (radialVector c u q s) := by
    intro Y
    simpa only [zero_smul, add_zero] using radialEnergy_rate hu c q (affine_path_rate s Y)
  exact ⟨fun h => radialArea_ext hu fun Y => (h Y).unique (he Y), fun e => e.symm ▸ he⟩

theorem radialVector_formula (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s : Radial n) :
    radialVector c u q s =
      ((spinRate c q (radialConfig u s.1.1 s.1.2.1 s.2.1), -s.1.2.2,
        maxwellRate u c.r q s.1.1 s.1.2.1),s.2.2,scalarAcceleration c u s.1.1 s.2.1) := by
  let w := radialConfig u s.1.1 s.1.2.1 s.2.1
  change ((spinRate c q w, component (seedField u) (-paint u s.1.2.2),
    component (seedField u) (electricRate c q w)),readSite u (paintSite u s.2.2),
    readSite u (momentumRate c q w).2) = _
  have hv : component (seedField u) (paint u (-s.1.2.2)) = -s.1.2.2 := component_seed hu _
  rw [← paint_neg, hv, show w = radialConfig u s.1.1 s.1.2.1 s.2.1 from rfl,
    electric_radial hu, electric_projection hu, readSite_paint hu, higgs_radial hu]

/-- Żadne założenie o kierunku gęstości ani prądu nie jest potrzebne
do wariacji ograniczonej. Są to osobne warunki podniesienia. -/
theorem radialMotion_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (z : ℝ → Radial n) :
    RadialMotion c u q z ↔ ∀ t, HasDerivAt z (radialVector c u q (z t)) t := by
  have he (t : ℝ) :
      spinRate c q (radialConfig u (z t).1.1 (z t).1.2.1 (z t).2.1) =
        (-Complex.I) • jrDiracH c.m c.r c.gY (embed u q (z t).1.2.1)
          (asMatrices (paintSite u (z t).2.1)) (z t).1.1 := by
    simp only [spinRate,dirac,bundled,radialConfig,links_paint hu]
  simp only [radialVector_formula hu, he]
  constructor
  · rintro ⟨hψ,h⟩ t
    obtain ⟨ha,hφ,he',hp⟩ := h t
    exact ((isoDeriv_vector.mp (hψ t)).prodMk (ha.prodMk he')).prodMk (hφ.prodMk hp)
  · intro h
    have hh (t : ℝ) := (derivative_prod_iff _ _ _).mp (h t)
    have hs (t : ℝ) := (derivative_prod_iff _ _ _).mp (hh t).1
    have hf (t : ℝ) := (derivative_prod_iff _ _ _).mp (hs t).2
    have hp (t : ℝ) := (derivative_prod_iff _ _ _).mp (hh t).2
    exact ⟨fun t => isoDeriv_vector.mpr (hs t).1,
      fun t => ⟨(hf t).1,(hp t).1,(hf t).2,(hp t).2⟩⟩

theorem radial_variation_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (z : ℝ → Radial n) :
    (∀ t, ∃ X, RadialHamilton c u q (z t) X ∧ HasDerivAt z X t) ↔ RadialMotion c u q z := by
  rw [radialMotion_iff hu]
  simp only [radialHamilton_iff hu,exists_eq_left]

end SeedCore.V5.LieA

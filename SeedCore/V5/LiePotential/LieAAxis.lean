import SeedCore.V5.LiePotential.LieAEnergy
import SeedCore.V5.YangMills.B1RestrictHamilton
import SeedCore.V5.YangMills.B1YMProjection

/-!
# Ograniczenie do stabilizatora bez ograniczenia kąta

Po ustaleniu Φ = Hᵤ i Π = 0 różnica względem energii nakrycia 36A jest
stała. Wariacja ograniczona dostaje dokładnie równania L5, dla wszystkich
rzeczywistych strumieni i sprzężeń. Osobno badamy styczność pełnego pola.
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
open SeedCore.V5.B1Restrict (axis_self faceSum linkPair emEnergy_faces Energy coverEnergy
  hamiltonPath hamilton_cover_iff spinHamilton)

variable {n : Fin 3 → ℕ} {u : SeedPair}

def seedField (u : SeedPair) : Scalar n := fun _ => fromSeed u

def axisConfig (u : SeedPair) (Ψ : DoubletField n) (A : LinkArray n) : Config n :=
  ((paint u A, seedField u), Ψ)

def axisState (u : SeedPair) (Ψ : DoubletField n) (A E : LinkArray n) : Space n :=
  state (paint u A) (seedField u) Ψ (paint u E) 0

def axisLift (u : SeedPair) (s : JRState n) : Space n := axisState u s.1 s.2.1 s.2.2

def readAxis (u : SeedPair) (s : Space n) : JRState n :=
  (s.1.2, component (seedField u) s.1.1.1, component (seedField u) (electric s))

theorem readAxis_lift (hu : normSq u = 1) (s : JRState n) :
    readAxis u (axisLift u s) = s := by
  refine Prod.ext rfl (Prod.ext (component_seed hu s.2.1) ?_)
  change component (seedField u) (electric (state _ _ _ _ _)) = _
  rw [electric_state]
  exact component_seed hu s.2.2

theorem axisLift_injective (hu : normSq u = 1) : Function.Injective (axisLift (n := n) u) :=
  Function.LeftInverse.injective (readAxis_lift hu)

theorem paint_rate (u : SeedPair) {A : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ}
    (hd : HasDerivAt A V t) :
    HasDerivAt (fun s => paint u (A s)) (paint u V) t :=
  hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd a) x).smul_const (fromSeed u)

theorem component_rate (u : SeedPair) {A : ℝ → Electric n} {V : Electric n} {t : ℝ}
    (hd : HasDerivAt A V t) :
    HasDerivAt (fun s => component (seedField u) (A s)) (component (seedField u) V) t := by
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => ?_
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd a) x
  simp only [component, trPair_comm _ (seedField u x).val]
  exact (colorMetric (seedField u x)).hasFDerivAt.comp_hasDerivAt t h

theorem paint_neg (u : SeedPair) (A : LinkArray n) : paint u (-A) = -paint u A := by
  funext a x
  exact _root_.neg_smul (A a x) (fromSeed u)

theorem kinetic_paint (hu : normSq u = 1) (E : LinkArray n) :
    kinetic (paint u E, 0) = linkPair E E / 2 := by
  have hz : trPair 0 0 = 0 := by simp [trPair]
  simp only [kinetic, metric_apply, momentumForm, paint, Submodule.coe_smul,
    trPair_smul_left, trPair_smul, seed_length hu, mul_one, Pi.zero_apply, Submodule.coe_zero,
    hz, Finset.sum_const_zero, add_zero, linkPair]

variable [∀ a, NeZero (n a)]

theorem fieldFlux_paint (u : SeedPair) (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    fieldFlux (paint u A) a b x = flux A a b x • fromSeed u := by
  simp only [fieldFlux, paint, SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux]
  module

theorem curlForce_paint (u : SeedPair) (A : LinkArray n) :
    curlForce (paint u A) = paint u (magnetic A) := by
  funext a x
  simp only [curlForce, fieldFlux_paint, paint, magnetic, coDiv, diff, Finset.sum_smul, sub_smul]

theorem magEnergy_paint (hu : normSq u = 1) (A : LinkArray n) :
    magEnergy (paint u A) = faceSum (fun a b x => flux A a b x ^ 2) / 4 := by
  simp only [magEnergy, fieldFlux_paint, colorMetric_apply, Submodule.coe_smul, trPair_smul_left,
    trPair_smul, seed_length hu, mul_one, sq]

theorem maxwell_energy (hu : normSq u = 1) (A E : LinkArray n) :
    kinetic (paint u E, 0) + magEnergy (paint u A) = emEnergy A E := by
  rw [kinetic_paint hu, magEnergy_paint hu, emEnergy_faces]

theorem covariantDiff_axis (hu : normSq u = 1) (q : ℝ) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) : covariantDiff (embed u q A) (seedField u) a x = 0 :=
  sub_eq_zero.mpr (embed_stabilizes hu q A a x).2

theorem spatial_axis (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    spatial (embed u q A) (seedField u) = 0 := by
  simp [spatial, covariantDiff_axis hu, trPair]

def axisEnergy (c : Couplings) (u : SeedPair) (q : ℝ) : Energy n :=
  fun Ψ A E => energy c q (axisState u Ψ A E)

theorem axisEnergy_eq (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A E : LinkArray n) :
    axisEnergy c u q Ψ A E = quartic (n := n) c (seedField u) +
      coverEnergy u c.m c.r c.gY q Ψ A E := by
  rw [axisEnergy, axisState, energy_formula, links_paint hu, spatial_axis hu]
  change kinetic _ + (magEnergy _ + (0 + quartic c _ +
    jrEnergy c.m c.r c.gY (embed u q A) (fun _ => blochHiggs u) Ψ)) =
      quartic c (seedField u) + (emEnergy A E +
        jrEnergy c.m c.r c.gY (embed u q A) (fun _ => blochHiggs u) Ψ)
  rw [← maxwell_energy hu]
  ring

omit [∀ a, NeZero (n a)] in
theorem hamiltonPath_shift (W : Energy n) (d : ℝ) (Ψ : ℝ → DoubletField n)
    (A E : ℝ → LinkArray n) :
    hamiltonPath (fun X Y Z => d + W X Y Z) Ψ A E ↔ hamiltonPath W Ψ A E := by
  constructor
  · intro h t
    obtain ⟨v,V,Z,hψ,ha,he,hs,hf⟩ := h t
    refine ⟨v,V,Z,hψ,ha,he,fun D => ?_,fun D F => ?_⟩
    · simpa only [add_sub_cancel_left] using (hs D).sub_const d
    · simpa only [add_sub_cancel_left] using (hf D F).sub_const d
  · intro h t
    obtain ⟨v,V,Z,hψ,ha,he,hs,hf⟩ := h t
    exact ⟨v,V,Z,hψ,ha,he,fun D => (hs D).const_add d, fun D F => (hf D F).const_add d⟩

/-- Wariacja rzeczywistego ograniczenia pełnego Hamiltonianu. -/
theorem hamilton_axis_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) :
    hamiltonPath (axisEnergy c u q) Ψ A E ↔ embeddedJRMaxwell u c.m c.r c.gY q Ψ A E := by
  have he : axisEnergy (n := n) c u q = fun X Y Z =>
      quartic (n := n) c (seedField u) + coverEnergy u c.m c.r c.gY q X Y Z :=
    funext fun X => funext fun Y => funext (axisEnergy_eq hu c q X Y)
  rw [he, hamiltonPath_shift, hamilton_cover_iff hu]

end SeedCore.V5.LieA

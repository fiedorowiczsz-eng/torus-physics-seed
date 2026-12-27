import SeedCore.V5.LiePotential.LieAMoment

/-!
# Ograniczenie pełnej formy symplektycznej do osi

Wariujemy jednocześnie Ψ, a oraz e wewnątrz rzeczywistej przestrzeni.
Osadzenie położeń jest afiniczne, a osadzenie prędkości ma zerowe
składowe skalarne. Otrzymane równanie porównujemy bezpośrednio
z zasadą Hamiltona 36A dla niezwartej energii Maxwellowskiej.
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
open SeedCore.V5.B1Restrict (linkPair linkDeriv_vector isoDeriv_vector hamiltonPath
  coverEnergy hamilton_cover_iff)

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem readAxis_variation (hu : normSq u = 1) (X : JRState n) :
    readAxis u (axisVariation u X) = X := by
  refine Prod.ext rfl (Prod.ext (component_seed hu X.2.1) ?_)
  change component (seedField u) (electric (state _ _ _ _ _)) = _
  rw [electric_state]
  exact component_seed hu X.2.2

theorem metric_axis_test (u : SeedPair) (p : Mom n) (A : LinkArray n) :
    metric p (paint u A,0) = linkPair A (component (seedField u) p.1) := by
  have hz (K : Mat2) : trPair K 0 = 0 := by simp [trPair]
  simp only [metric_apply,momentumForm,paint,Submodule.coe_smul,trPair_smul,
    Pi.zero_apply,Submodule.coe_zero,hz,Finset.sum_const_zero,add_zero,linkPair,component,seedField]

/-- Znaki odpowiadają pędowi −E, a spinArea jest formą 2 Im. -/
theorem symp_axis_test (u : SeedPair) (X : Space n) (Y : JRState n) :
    symp X (axisVariation u Y) =
      linkPair Y.2.1 (readAxis u X).2.2 - linkPair Y.2.2 (readAxis u X).2.1 +
        spinArea (readAxis u X).1 Y.1 := by
  have he : component (seedField u) (-X.2.1) = -component (seedField u) X.2.1 := by
    funext a x
    simp [component, trPair, neg_div]
  simp only [symp,axisVariation,state,← paint_neg,metric_axis_test,readAxis,electric,he,
    linkPair,Pi.neg_apply,mul_neg,neg_mul,Finset.sum_neg_distrib]
  ring

theorem axis_projection_symp (hu : normSq u = 1) (X : Space n) (Y : JRState n) :
    symp (axisVariation u (readAxis u X)) (axisVariation u Y) = symp X (axisVariation u Y) := by
  rw [symp_axis_test,readAxis_variation hu,symp_axis_test]

theorem symp_axis_nondegenerate (hu : normSq u = 1) {X Y : JRState n}
    (h : ∀ Z, symp (axisVariation u X) (axisVariation u Z) =
      symp (axisVariation u Y) (axisVariation u Z)) : X = Y := by
  apply Function.LeftInverse.injective (readAxis_variation hu)
  apply symp_nondegenerate
  intro Z
  have he (W : JRState n) : symp (axisVariation u W) Z =
      symp (axisVariation u W) (axisVariation u (readAxis u Z)) := by
    rw [symp_skew, ← axis_projection_symp hu Z W, ← symp_skew]
  rw [he X,he Y,h]

variable [∀ a, NeZero (n a)]

def AxisHamilton (c : Couplings) (u : SeedPair) (q : ℝ) (s X : JRState n) : Prop :=
  ∀ Y : JRState n, HasDerivAt (fun r : ℝ => energy c q (axisLift u (s + r • Y)))
    (symp (axisVariation u X) (axisVariation u Y)) 0

theorem axisHamilton_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s X : JRState n) :
    AxisHamilton c u q s X ↔ X = readAxis u (vector c q (axisLift u s)) := by
  have he : AxisHamilton c u q s (readAxis u (vector c q (axisLift u s))) := by
    intro Y
    rw [axis_projection_symp hu]
    simpa only [zero_smul,add_zero] using energy_rate c q (axisLift_rate u (affine_path_rate s Y))
  constructor
  · intro h
    exact symp_axis_nondegenerate hu fun Y => (h Y).unique (he Y)
  · rintro rfl
    exact he

theorem projected_vector (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s : JRState n) :
    readAxis u (vector c q (axisLift u s)) =
      ((-Complex.I) • jrDiracH c.m c.r c.gY (embed u q s.2.1) (fun _ => blochHiggs u) s.1,
        -s.2.2,maxwellRate u c.r q s.1 s.2.1) := by
  change (spinRate c q (axisConfig u s.1 s.2.1),component (seedField u) (-paint u s.2.2),
    component (seedField u) (electricRate c q (axisConfig u s.1 s.2.1))) = _
  have he : component (seedField u) (paint u (-s.2.2)) = -s.2.2 := component_seed hu _
  rw [← paint_neg,he,electric_projection hu]
  simp only [spinRate,dirac,bundled,axisConfig,links_paint hu]
  rfl

theorem axis_intrinsic_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s : ℝ → JRState n) :
    (∀ t, ∃ X, AxisHamilton c u q (s t) X ∧ HasDerivAt s X t) ↔ Reduced c u q s := by
  simp only [axisHamilton_iff hu,exists_eq_left,projected_vector hu]
  constructor
  · intro h
    have hh (t : ℝ) := (derivative_prod_iff _ _ _).mp (h t)
    have hf (t : ℝ) := (derivative_prod_iff _ _ _).mp (hh t).2
    exact ⟨fun t => isoDeriv_vector.mpr (hh t).1,
      fun t => linkDeriv_vector.mpr (hf t).1,fun t => linkDeriv_vector.mpr (hf t).2⟩
  · intro hd t
    exact (isoDeriv_vector.mp (hd.1 t)).prodMk
      ((linkDeriv_vector.mp (hd.2.1 t)).prodMk (linkDeriv_vector.mp (hd.2.2 t)))

/-- Po jednej stronie różniczka i forma pochodzą bezpośrednio z pełnej
teorii. Po drugiej stoją dokładnie energia i wariacja Research 36A. -/
theorem axis_intrinsic_iff_cover (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (s : ℝ → JRState n) :
    (∀ t, ∃ X, AxisHamilton c u q (s t) X ∧ HasDerivAt s X t) ↔
      hamiltonPath (coverEnergy u c.m c.r c.gY q) (fun t => (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  rw [axis_intrinsic_iff hu,hamilton_cover_iff hu]
  rfl

theorem axis_intrinsic_global (hu : normSq u = 1) (c : Couplings) (q : ℝ) (s₀ : JRState n) :
    ∃! s : ℝ → JRState n, s 0 = s₀ ∧
      ∀ t, ∃ X, AxisHamilton c u q (s t) X ∧ HasDerivAt s X t := by
  simp only [axis_intrinsic_iff hu]
  exact reduced_global hu c q s₀

end SeedCore.V5.LieA

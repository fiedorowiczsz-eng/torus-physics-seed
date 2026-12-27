import SeedCore.V5.LiePotential.LieAForces
import SeedCore.V5.LiePotential.LieAAxis
import SeedCore.V5.LiePotential.LieAProjection
import SeedCore.V5.YangMills.B1RestrictForces
import SeedCore.V5.YangMills.B1RestrictHiggs

/-!
# Warunek styczności do osi

Uzgodnienie na składowej podłużnej jest automatyczne. Wyjście z sektora
mierzą prąd poprzeczny po złożeniu z d exp i pełny, trójskładowy bilans
źródła skalarnego. Zwykłe currentAligned jest warunkiem wystarczającym
także w punktach osobliwych wykładnika.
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
open SeedCore.V5.B1Restrict (axis axis_self currentAligned scalarBalanced scalarResidual axialSource)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

def maxwellRate (u : SeedPair) (r q : ℝ) (Ψ : DoubletField n) (A : LinkArray n) :
    LinkArray n := magnetic A - jrChargeCurrent u r q (embed u q A) Ψ

theorem maxwellRate_apply (hu : normSq u = 1) (r q : ℝ) (Ψ : DoubletField n)
    (A : LinkArray n) (a : Fin 3) (x : Sites n) :
    maxwellRate u r q Ψ A a x =
      magnetic A a x + q * jrCurrent (blochHiggs u) r (embed u q A) Ψ a x := by
  simp only [maxwellRate, jrCharge_eq_axis hu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    neg_mul, sub_neg_eq_add]

theorem current_scale (q : ℝ) (K : Color) (r : ℝ) (U : Links n) (Ψ : DoubletField n)
    (a : Fin 3) (x : Sites n) :
    jrCurrent (q • K : Color).val r U Ψ a x = q * jrCurrent K.val r U Ψ a x := by
  have h := congrFun (congrFun (jrCurrent_linear K.val 0 q 0 r U Ψ) a) x
  rw [Submodule.coe_smul]
  simpa only [Complex.ofReal_zero, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul,
    Complex.coe_smul] using h

omit [∀ a, NeZero (n a)] in
theorem paint_pair (u : SeedPair) (A : LinkArray n) (a : Fin 3) (x : Sites n) (K : Color) :
    trPair (paint u A a x).val K.val = A a x * axis u K.val := by
  rw [paint, Submodule.coe_smul, trPair_smul_left, trPair_comm]
  rfl

theorem electric_axis (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) (a : Fin 3) (x : Sites n) (K : Color) :
    trPair (electricRate c q (axisConfig u Ψ A) a x).val K.val =
      magnetic A a x * axis u K.val +
      jrCurrent (dexp q (A a x • fromSeed u) K).val c.r (embed u q A) Ψ a x := by
  rw [electric_formula]
  have hl (D : Color) : linkResponse (embed u q A) (seedField u) a x D = 0 := by
    rw [linkResponse, covariantDiff_axis hu]
    simp [trPair]
  simp only [axisConfig, links_paint hu, curlForce_paint, paint_pair, hl, zero_add]
  rfl

theorem electric_projection (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) :
    component (seedField u) (electricRate c q (axisConfig u Ψ A)) = maxwellRate u c.r q Ψ A := by
  funext a x
  have h : axis u (fromSeed u).val = 1 := axis_self hu
  rw [component, seedField, electric_axis hu, dexp_radial, h, mul_one, current_scale,
    maxwellRate_apply hu]
  rfl

/-- Prąd przetestowany na faktycznie realizowanych zmianach łącza. -/
def PulledAligned (u : SeedPair) (r q : ℝ) (Ψ : DoubletField n) (A : LinkArray n) : Prop :=
  ∀ a x (K : Color), jrCurrent (dexp q (A a x • fromSeed u) K).val r (embed u q A) Ψ a x =
    q * axis u K.val * jrCurrent (blochHiggs u) r (embed u q A) Ψ a x

theorem pulled_of_aligned (hu : normSq u = 1) {r q : ℝ} {Ψ : DoubletField n} {A : LinkArray n}
    (hj : currentAligned u r (embed u q A) Ψ) : PulledAligned u r q Ψ A := by
  intro a x K
  rw [hj a x _ (dexp q (A a x • fromSeed u) K).property, dexp_axis hu]

theorem electric_axis_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) :
    electricRate c q (axisConfig u Ψ A) = paint u (maxwellRate u c.r q Ψ A) ↔
      PulledAligned u c.r q Ψ A := by
  constructor
  · intro h a x K
    have hh := electric_axis hu c q Ψ A a x K
    rw [h, paint_pair, maxwellRate_apply hu] at hh
    linarith
  · intro h
    funext a x
    apply color_ext
    intro K
    rw [electric_axis hu, h a x K, paint_pair, maxwellRate_apply hu]
    ring

theorem higgs_axis (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) (x : Sites n) (K : Color) :
    trPair ((momentumRate c q (axisConfig u Ψ A)).2 x).val K.val =
      -scalarResidual u c.lam c.v c.gY Ψ x K.val := by
  have hl : adjointLaplacian (embed u q A) (seedField u) x = 0 := by
    simp [adjointLaplacian, covariantDiff_axis hu]
  rw [higgs_formula, higgsRHS]
  simp only [axisConfig, bundled, links_paint hu, hl, seedField, seed_length hu]
  have hz : trPair 0 K.val = 0 := by simp [trPair]
  have he : trPair (fromSeed u).val K.val = axis u K.val := trPair_comm _ _
  rw [hz, he, scalarResidual]
  change 0 - _ - (c.gY * axialSource K.val (Ψ x)) = _
  ring

theorem higgs_axis_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) :
    (momentumRate c q (axisConfig u Ψ A)).2 = 0 ↔
      scalarBalanced u c.lam c.v c.gY Ψ := by
  constructor
  · intro h x K hK
    have he := higgs_axis hu c q Ψ A x (⟨K,hK⟩ : Color)
    rw [h] at he
    simpa [trPair] using he.symm
  · intro h
    funext x
    apply color_ext
    intro K
    rw [higgs_axis hu, h x _ K.property]
    simp [trPair]

end SeedCore.V5.LieA

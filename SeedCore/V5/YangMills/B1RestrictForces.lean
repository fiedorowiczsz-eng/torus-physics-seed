import SeedCore.V5.YangMills.B1RestrictPlaquette

/-!
# Rozdzielenie podłużnej i poprzecznej części siły elektrycznej

Testujemy wszystkie pola generatorów. Przejście od sumy do jednej krawędzi
jest dowodzone przy użyciu kierunków o nośniku jednopunktowym.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix

variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

def edgeTest (a : Fin 3) (x : Sites n) (M : Mat2) : NonAbelianLinks n 2 :=
  fun i y => if i = a then if y = x then M else 0 else 0

theorem edgeTest_alg (a : Fin 3) (x : Sites n) {M : Mat2} (hM : IsSu2Alg M) :
    AlgLinks (edgeTest a x M) := by
  intro i y
  by_cases hi : i = a
  · by_cases hy : y = x
    · simpa only [edgeTest, ite_eq_left hi, ite_eq_left hy] using hM
    · simp [edgeTest, hi, hy, IsSu2Alg]
  · simp [edgeTest, hi, IsSu2Alg]

theorem edgeTest_pair (u : SeedPair) (a : Fin 3) (x : Sites n) (M : Mat2) (V : LinkArray n) :
    linkPair (axisField u (edgeTest a x M)) V = axis u M * V a x := by
  have hz : axis u 0 = 0 := by simp [axis, colourPair]
  unfold linkPair axisField
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single x]
    · simp [edgeTest]
    · intro y _ hy
      simp [edgeTest, hy, hz]
    · simp
  · intro i _ hi
    simp [edgeTest, hi, hz]
  · simp

variable [∀ a, NeZero (n a)]

theorem jrCurrent_zero_gen (r : ℝ) (U : NonAbelianLinks n 2) (Ψ : DoubletField n) :
    jrCurrent 0 r U Ψ = 0 := by
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using jrCurrent_linear 0 0 0 0 r U Ψ

theorem edgeTest_current (r : ℝ) (U : NonAbelianLinks n 2) (Ψ : DoubletField n)
    (a : Fin 3) (x : Sites n) (M : Mat2) :
    (∑ i, ∑ y, jrCurrent (edgeTest a x M i y) r U Ψ i y) = jrCurrent M r U Ψ a x := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single x]
    · simp [edgeTest]
    · intro y _ hy
      simp [edgeTest, hy, jrCurrent_zero_gen]
    · simp
  · intro i _ hi
    simp [edgeTest, hi, jrCurrent_zero_gen]
  · simp

def currentAligned (u : SeedPair) (r : ℝ) (U : NonAbelianLinks n 2) (Ψ : DoubletField n) : Prop :=
  ∀ a x K, IsSu2Alg K → jrCurrent K r U Ψ a x =
    axis u K * jrCurrent (blochHiggs u) r U Ψ a x

theorem currentAligned_pure (hu : normSq u = 1) (r q : ℝ)
    (A : LinkArray n) (D : DiracField n) :
    currentAligned u r (embed u q A) (join u 0 D) :=
  fun a x _ hK => pure_current hu hK r q A D a x

/-- Równanie w słabej postaci względem algebry, przed eliminacją składowych
poprzecznych. Pole Z może być dowolną obliczoną siłą osiową. -/
def forceTests (u : SeedPair) (r q : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) (E : ℝ → LinkArray n) (t : ℝ) (Z : LinkArray n) : Prop :=
  ∀ K, AlgLinks K → HasDerivAt (fun s => linkPair (axisField u K) (E s))
    (q * (linkPair (axisField u K) Z / q + ∑ a, ∑ x, jrCurrent (K a x) r U Ψ a x)) t

theorem forceTests_iff (hu : normSq u = 1) (hq : q ≠ 0) (r : ℝ) (U : NonAbelianLinks n 2)
    (Ψ : DoubletField n) (E : ℝ → LinkArray n) (t : ℝ) (Z : LinkArray n) :
    forceTests u r q U Ψ E t Z ↔
      (∀ a x, HasDerivAt (fun s => E s a x)
        (Z a x - jrChargeCurrent u r q U Ψ a x) t) ∧ currentAligned u r U Ψ := by
  constructor
  · intro h
    have hl (a x K) (hK : IsSu2Alg K) :
        HasDerivAt (fun s => axis u K * E s a x)
          (axis u K * Z a x + q * jrCurrent K r U Ψ a x) t := by
      have hh := h (edgeTest a x K) (edgeTest_alg a x hK)
      simpa only [edgeTest_pair, edgeTest_current, mul_add, mul_div_cancel₀ _ hq] using hh
    have ha (a x) : HasDerivAt (fun s => E s a x)
        (Z a x + q * jrCurrent (blochHiggs u) r U Ψ a x) t := by
      simpa only [axis_self hu, one_mul] using hl a x _ (axis_alg u)
    constructor
    · intro a x
      simpa only [jrCharge_eq_axis hu, Pi.smul_apply, smul_eq_mul, neg_mul,
        sub_neg_eq_add] using ha a x
    · intro a x K hK
      have hh := (hl a x K hK).unique ((ha a x).const_mul (axis u K))
      apply mul_left_cancel₀ hq
      linarith
  · rintro ⟨he,hj⟩ K hK
    have hl : HasDerivAt (fun s => linkPair (axisField u K) (E s))
        (∑ a, ∑ x, axis u (K a x) * (Z a x - jrChargeCurrent u r q U Ψ a x)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (he a x).const_mul _
    refine hl.congr_deriv ?_
    rw [mul_add, mul_div_cancel₀ _ hq]
    simp only [linkPair, axisField, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hj a x _ (hK a x), jrCharge_eq_axis hu]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end SeedCore.V5.B1Restrict

import SeedCore.V5.YangMills.B1YMKinematics
import SeedCore.V5.YangMills.B1YMCoupling

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Wariacje na jednym łączu i w jednym wierzchołku, również na małych torusach. -/

variable {n : Fin 3 → ℕ}

def electricTest (a : Fin 3) (x : Sites n) (K : Color) : Mom n :=
  ((fun b y => if b = a then if y = x then K else 0 else 0), 0)

def scalarTest (x : Sites n) (K : Color) : Mom n :=
  (0, fun y => if y = x then K else 0)

theorem electricTest_pair (p : Mom n) (a : Fin 3) (x : Sites n) (K : Color) :
    metric p (electricTest a x K) = trPair (p.1 a x).val K.val := by
  rw [metric_apply, momentumForm]
  have hz : (∑ y, trPair (p.2 y).val ((electricTest a x K).2 y).val) = 0 := by
    simp [electricTest,trPair]
  rw [hz, add_zero, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single x]
    · simp [electricTest]
    · intro y _ hy
      simp [electricTest,hy,trPair]
    · simp
  · intro b _ hb
    simp [electricTest,hb,trPair]
  · simp

theorem scalarTest_pair (p : Mom n) (x : Sites n) (K : Color) :
    metric p (scalarTest x K) = trPair (p.2 x).val K.val := by
  rw [metric_apply, momentumForm]
  have hz : (∑ a, ∑ y, trPair (p.1 a y).val ((scalarTest x K).1 a y).val) = 0 := by
    simp [scalarTest,trPair]
  rw [hz, zero_add, Finset.sum_eq_single x]
  · simp [scalarTest]
  · intro y _ hy
    simp [scalarTest,hy,trPair]
  · simp

theorem turn_derivative (K : Mat2) :
    HasDerivAt (turn K) (Complex.I • K) 0 := by
  have hc : HasDerivAt (fun t => (Real.cos t : ℂ)) ((-Real.sin (0 : ℝ) : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_cos 0)
  have hd : HasDerivAt (fun t => (Real.sin t : ℂ)) ((Real.cos 0 : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_sin 0)
  refine ((hc.smul_const (1 : Mat2)).add
    ((hd.mul_const Complex.I).smul_const K)).congr_deriv ?_
  simp

def linkCurve (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) (t : ℝ) : Fields n :=
  (replaceLink w.1 a x (turn K.val t * w.1 a x), w.2)

theorem linkCurve_zero (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) :
    linkCurve w a x K 0 = w := by
  apply Prod.ext
  · funext b y
    by_cases h : b = a
    · subst b
      by_cases hy : y = x
      · subst y
        simp [linkCurve, replaceLink, turn_zero]
      · simp [linkCurve, replaceLink, hy]
    · simp [linkCurve, replaceLink, h]
  · rfl

theorem linkCurve_rate (w : Fields n) (a : Fin 3) (x : Sites n) (K : Color) :
    HasDerivAt (linkCurve w a x K) (-(tangent w (electricTest a x K))) 0 := by
  refine (derivative_prod_iff _ _ _).mpr ⟨?_,?_⟩
  · refine hasDerivAt_pi.mpr fun b => hasDerivAt_pi.mpr fun y => ?_
    by_cases h : b = a
    · subst b
      by_cases hy : y = x
      · subst y
        simp only [linkCurve, replaceLink, tangent_apply, electricTest, ite_true,
          Prod.fst_neg, Pi.neg_apply, linkSpeed, neg_smul, neg_neg]
        simpa only [Matrix.smul_mul] using (turn_derivative K.val).mul_const (w.1 a x)
      · simp [linkCurve, replaceLink, hy, tangent_apply, electricTest, linkSpeed]
        exact hasDerivAt_const _ _
    · simp [linkCurve, replaceLink, h, tangent_apply, electricTest, linkSpeed]
      exact hasDerivAt_const _ _
  · simp [linkCurve, tangent_apply, electricTest]
    exact hasDerivAt_const _ _

def scalarCurve (w : Fields n) (x : Sites n) (K : Color) (t : ℝ) : Fields n :=
  (w.1, w.2.1 + t • (scalarTest x K).2, w.2.2)

theorem scalarCurve_zero (w : Fields n) (x : Sites n) (K : Color) :
    scalarCurve w x K 0 = w := by simp [scalarCurve]

theorem scalarCurve_rate (w : Fields n) (x : Sites n) (K : Color) :
    HasDerivAt (scalarCurve w x K) (tangent w (scalarTest x K)) 0 := by
  have h : HasDerivAt (fun t : ℝ => w.2.1 + t • (scalarTest x K).2)
      (scalarTest x K).2 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const (scalarTest x K).2).const_add w.2.1).congr_deriv ?_
    exact one_smul ℝ _
  have he : tangent w (scalarTest x K) = (0,(scalarTest x K).2,0) := by
    simp [tangent_apply, scalarTest, linkSpeed]
    rfl
  rw [he]
  exact (hasDerivAt_const _ _).prodMk (h.prodMk (hasDerivAt_const _ _))

variable [∀ a, NeZero (n a)]

theorem scalarCurve_matter (c : Couplings) (w : Fields n) (x : Sites n) (K : Color) (t : ℝ) :
    matter c (scalarCurve w x K t) =
      matter c w + t * yukawaSource c (w.2.2 x) K := by
  have h₀ (X : IsoSpinor) : yukawaSource c X 0 = 0 := by
    have hz : isoActSpinor 0 (onSpin axial X) = 0 := by
      change isoTensor 0 (onSpin axial X) = _
      rw [map_zero, _root_.zero_apply]
    have hi : jrInner X 0 = 0 := by
      simpa only [zero_smul,zero_mul] using jrInner_smul X X (0 : ℂ)
    simp [yukawaSource,hz,hi]
  have he : (∑ y, yukawaSource c (w.2.2 y) ((scalarTest x K).2 y)) =
      yukawaSource c (w.2.2 x) K := by
    rw [Finset.sum_eq_single x]
    · simp [scalarTest]
    · intro y _ h
      simp [scalarTest,h,h₀]
    · simp
  simp only [scalarCurve, matter, jrEnergy_decomp, asMatrices, Pi.add_apply, Pi.smul_apply,
    Submodule.coe_add, Submodule.coe_smul, onsite_shift, Finset.sum_add_distrib, ← Finset.mul_sum,
    he]
  ring


end SeedCore.V5.B1YM

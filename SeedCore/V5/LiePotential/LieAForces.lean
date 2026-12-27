import SeedCore.V5.LiePotential.LieAEnergy
import SeedCore.V5.LiePotential.LieADifferential
import SeedCore.V5.YangMills.B1YMComponents

/-!
# Lokalne składowe sił

W równaniu elektrycznym prąd i moment od Higgsa działają na d exp[D],
nie na sam kierunek D. Wariacja po Higgsie jest identyczna jak w 36A.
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

variable {n : Fin 3 → ℕ}

def shiftConfig (w : Config n) (D : Mom n) (t : ℝ) : Config n :=
  (w.1 + t • D, w.2)

theorem shiftConfig_zero (w : Config n) (D : Mom n) : shiftConfig w D 0 = w := by
  simp [shiftConfig]

theorem shiftConfig_rate (w : Config n) (D : Mom n) :
    HasDerivAt (shiftConfig w D) (D, 0) 0 :=
  (affine_path_rate w.1 D).prodMk (hasDerivAt_const _ _)

theorem shiftConfig_link (q : ℝ) (w : Config n) (a : Fin 3) (x : Sites n) (K : Color) :
    HasDerivAt (fun t => bundled q (shiftConfig w (electricTest a x K) t))
      (-(tangent (bundled q w) (electricTest a x (dexp q (w.1.1 a x) K)))) 0 := by
  refine (derivative_prod_iff _ _ _).mpr ⟨?_, ?_⟩
  · refine hasDerivAt_pi.mpr fun b => hasDerivAt_pi.mpr fun y => ?_
    have h := transport_path q (affine_path_rate (w.1.1 b y) ((electricTest a x K).1 b y))
    have hJ : dexp q (w.1.1 b y) ((electricTest a x K).1 b y) =
        (electricTest a x (dexp q (w.1.1 a x) K)).1 b y := by
      by_cases hb : b = a
      · subst b
        by_cases hy : y = x
        · subst y
          simp [electricTest]
        · simp [electricTest, hy]
      · simp [electricTest, hb]
    rw [zero_smul, add_zero, hJ] at h
    refine h.congr_deriv ?_
    simp only [tangent_apply, Prod.fst_neg, Pi.neg_apply, linkSpeed, neg_smul, neg_neg]
    rfl
  · simp [tangent_apply, electricTest, bundled, shiftConfig]
    exact hasDerivAt_const _ _

variable [∀ a, NeZero (n a)]

theorem shift_work (c : Couplings) (q : ℝ) (w : Config n) (D : Mom n) :
    HasDerivAt (fun t => potentialEnergy c q (shiftConfig w D t))
      (-metric (momentumRate c q w) D) 0 := by
  have h := (potentialEnergy_deriv c q (shiftConfig w D 0)).comp_hasDerivAt 0
    (shiftConfig_rate w D)
  rw [shiftConfig_zero] at h
  rw [momentumRate_pair, neg_neg]
  exact h

theorem coupling_link_rate (c : Couplings) (q : ℝ) (w : Config n)
    (a : Fin 3) (x : Sites n) (K : Color) :
    HasDerivAt (fun t => couplingEnergy c (bundled q (shiftConfig w (electricTest a x K) t)))
      (linkResponse (links q w.1.1) w.1.2 a x (dexp q (w.1.1 a x) K) +
        jrCurrent (dexp q (w.1.1 a x) K).val c.r (links q w.1.1) w.2 a x) 0 := by
  let W := bundled q w
  let J := dexp q (w.1.1 a x) K
  let z := fun t => bundled q (shiftConfig w (electricTest a x K) t)
  have he (V : Fields n) := ((couplingEnergy_smooth c (n := n) (k := 1)).differentiable
    one_ne_zero V).hasFDerivAt
  have h₁ := (he (z 0)).comp_hasDerivAt 0 (shiftConfig_link q w a x K)
  have h₂ := (he (linkCurve W a x J 0)).comp_hasDerivAt 0 (linkCurve_rate W a x J)
  have hm := ((spatial_link_rate W a x J).add_const (quartic c W.2.1)).add
    (jrEnergy_current J.val c.m c.r c.gY W.1 (asMatrices W.2.1) W.2.2 a x)
  have hl := h₂.unique hm
  rw [linkCurve_zero] at hl
  have h0 : z 0 = W := by simp only [z, W, shiftConfig_zero]
  rw [h0] at h₁
  exact h₁.congr_deriv hl

/-- Fizyczna pochodna E ma znak przeciwny do pochodnej pędu −E. -/
def electricRate (c : Couplings) (q : ℝ) (w : Config n) : Electric n :=
  -(momentumRate c q w).1

theorem electric_formula (c : Couplings) (q : ℝ) (w : Config n)
    (a : Fin 3) (x : Sites n) (K : Color) :
    trPair (electricRate c q w a x).val K.val =
      trPair (curlForce w.1.1 a x).val K.val +
      (linkResponse (links q w.1.1) w.1.2 a x (dexp q (w.1.1 a x) K) +
       jrCurrent (dexp q (w.1.1 a x) K).val c.r (links q w.1.1) w.2 a x) := by
  let D := electricTest a x K
  have h := magEnergy_rate (affine_path_rate w.1.1 D.1)
  rw [zero_smul, add_zero] at h
  have he := (shift_work c q w D).unique (h.add (coupling_link_rate c q w a x K))
  have hm : edgeForm D.1 (curlForce w.1.1) = trPair (curlForce w.1.1 a x).val K.val := by
    have hh := electricTest_pair (curlForce w.1.1, 0) a x K
    rw [metric_comm, metric_apply, momentumForm] at hh
    have hz : ∀ M : Mat2, trPair M 0 = 0 := by simp [trPair]
    simp only [Pi.zero_apply, Submodule.coe_zero, hz, Finset.sum_const_zero, add_zero] at hh
    exact hh
  rw [hm] at he
  unfold D at he
  rw [electricTest_pair] at he
  rw [electricRate, Pi.neg_apply, Pi.neg_apply, Submodule.coe_neg]
  have hn (M : Mat2) : trPair (-M) K.val = -trPair M K.val := by
    simp [trPair, neg_div]
  rw [hn]
  exact he

theorem higgs_formula (c : Couplings) (q : ℝ) (w : Config n)
    (x : Sites n) (K : Color) :
    trPair ((momentumRate c q w).2 x).val K.val = higgsRHS c (bundled q w) x K := by
  let D := scalarTest x K
  let W := bundled q w
  have hu (t : ℝ) : potentialEnergy c q (shiftConfig w D t) =
      magEnergy w.1.1 - wilson W.1 + potential c (scalarCurve W x K t) := by
    simp only [potentialEnergy, couplingEnergy, W, bundled, shiftConfig, D, scalarTest,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
      potential, bosonic, scalarCurve]
    ring
  have hd := (potential_deriv c (scalarCurve W x K 0)).comp_hasDerivAt 0
    (scalarCurve_rate W x K)
  rw [scalarCurve_zero] at hd
  have h := shift_work c q w D
  simp only [hu] at h
  have he := h.unique (hd.const_add (magEnergy w.1.1 - wilson W.1))
  rw [higgsRHS_eq, ← scalarTest_pair, ← scalarTest_pair, force_pair]
  have hl := congrArg Neg.neg he
  rw [neg_neg] at hl
  exact hl

end SeedCore.V5.LieA

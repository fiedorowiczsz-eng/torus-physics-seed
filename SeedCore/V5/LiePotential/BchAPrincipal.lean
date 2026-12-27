import SeedCore.V5.LiePotential.BchAExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Jawny lokalny logarytm na SU(2) poza −I

Na jednostkowych kwaternionach argument θ = arccos(Re u) należy do [0,π].
Wzór Im u / sinc θ jest ciągły także w +I. Definicję przedłużamy na
otaczającą przestrzeń macierzy wyłącznie w celu sformułowania ciągłości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open scoped Quaternion
open SeedCore.V5.B6Cover (UnitQuat SU2 quatMatrix matrixQuat quatMatrix_matrixQuat
  quatMatrix_spinQuat matrixQuat_mem unitQuat_pythagoras exp_angle exists_im_axis
  exists_spinQuat quatMatrix_exp)
open SeedCore.L5_SO4Lie (mem_su2_iff_hermitian)

def radial (p : ℍ) : ℍ := (Real.sinc (Real.arccos p.re))⁻¹ • p.im

theorem sinc_nonzero (p : ℍ) (hp : -1 < p.re) :
    Real.sinc (Real.arccos p.re) ≠ 0 :=
  (Real.sinc_pos (by rw [abs_of_nonneg (Real.arccos_nonneg _)]; exact Real.arccos_lt_pi.mpr hp)).ne'

theorem radial_exp (p : UnitQuat) (hp : -1 < p.val.re) :
    NormedSpace.exp (radial p.val) = p.val := by
  obtain ⟨v,hv,hn,hi⟩ := exists_im_axis p.val
  have he := unitQuat_pythagoras p
  have hu : p.val.re ≤ 1 := by nlinarith [sq_nonneg ‖p.val.im‖]
  let t := Real.arccos p.val.re
  have hs : Real.sin t = ‖p.val.im‖ := by
    rw [show t = Real.arccos p.val.re from rfl, Real.sin_arccos,
      show 1 - p.val.re ^ 2 = ‖p.val.im‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have hid : (Real.sinc t)⁻¹ * ‖p.val.im‖ = t := by
    rw [← hs, inv_mul_eq_iff_eq_mul₀ (sinc_nonzero p.val hp)]
    by_cases hz : t = 0
    · simp [hz]
    · rw [Real.sinc_of_ne_zero hz, div_mul_cancel₀ _ hz]
  have hr : radial p.val = t • v := by
    change (Real.sinc t)⁻¹ • p.val.im = _
    rw [← hi, smul_smul, hid]
  rw [hr, exp_angle v hv hn t (Real.arccos_nonneg _), hs, hi,
    show Real.cos t = p.val.re from Real.cos_arccos hp.le hu, Quaternion.re_add_im]

theorem real_gt_neg_one {U : Mat2} (hu : IsSU2Mat U) (hne : U ≠ -1) :
    -1 < (matrixQuat U).re := by
  let g : SU2 := ⟨U, (su2_iff U).mpr hu⟩
  let p : UnitQuat := ⟨matrixQuat U, matrixQuat_mem g⟩
  have he := unitQuat_pythagoras p
  change -1 < p.val.re
  by_contra! h
  have h₁ : p.val.re = -1 := by nlinarith [sq_nonneg ‖p.val.im‖]
  have h₂ : p.val.im = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg p.val.im])
  have hp : p.val = -1 := by
    rw [← Quaternion.re_add_im p.val, h₁, h₂]
    simp
  apply hne
  calc U = quatMatrix p.val := (quatMatrix_matrixQuat g).symm
       _ = -1 := by rw [hp, map_neg, map_one]

/-- Mnożenie przez −i/q odwraca konwencję generatora w `link`. -/
def principal (q : ℝ) (U : Mat2) : Color :=
  (-q⁻¹) • (⟨Complex.I • quatMatrix (radial (matrixQuat U)), by
    apply (mem_su2_iff_hermitian _).mp
    obtain ⟨X,hX⟩ := exists_spinQuat (radial (matrixQuat U))
      (by rw [radial, Quaternion.re_smul, Quaternion.re_im, smul_zero])
    rw [← hX, quatMatrix_spinQuat]
    exact X.property⟩ : Color)

theorem principal_link {q : ℝ} (hq : q ≠ 0) {U : Mat2} (hu : IsSU2Mat U)
    (hne : U ≠ -1) : link q (principal q U) = U := by
  let g : SU2 := ⟨U, (su2_iff U).mpr hu⟩
  let p : UnitQuat := ⟨matrixQuat U, matrixQuat_mem g⟩
  have hid : (q : ℂ) * Complex.I * ((-q⁻¹ : ℝ) : ℂ) * Complex.I = 1 := by
    rw [Complex.ofReal_neg, Complex.ofReal_inv, mul_right_comm (q : ℂ), mul_assoc,
      Complex.I_mul_I, mul_neg, mul_one, mul_neg,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq), neg_neg]
  rw [link, principal, Submodule.coe_smul, real_scale]
  change NormedSpace.exp (((q : ℂ) * Complex.I) • (((-q⁻¹ : ℝ) : ℂ) •
    (Complex.I • quatMatrix (radial p.val)))) = U
  rw [smul_smul, smul_smul, hid, one_smul, ← quatMatrix_exp,
    radial_exp p (real_gt_neg_one hu hne)]
  exact quatMatrix_matrixQuat g

theorem radial_continuous {p : ℍ} (hp : -1 < p.re) : ContinuousAt radial p := by
  have hc : Continuous (fun r : ℍ => Real.sinc (Real.arccos r.re)) :=
    Real.continuous_sinc.comp (Real.continuous_arccos.comp Quaternion.continuous_re)
  exact (hc.continuousAt.inv₀ (sinc_nonzero p hp)).smul Quaternion.continuous_im.continuousAt

theorem principal_continuous (q : ℝ) {U : Mat2} (hu : IsSU2Mat U) (hne : U ≠ -1) :
    ContinuousAt (principal q) U := by
  have hm : Continuous matrixQuat := matrixQuat.continuous_of_finiteDimensional
  have hq : Continuous quatMatrix := quatMatrix.toLinearMap.continuous_of_finiteDimensional
  have hr : ContinuousAt (fun M => radial (matrixQuat M)) U :=
    (radial_continuous (real_gt_neg_one hu hne)).comp hm.continuousAt
  have hf : ContinuousAt (fun M => quatMatrix (radial (matrixQuat M))) U :=
    hq.continuousAt.comp hr
  apply tendsto_subtype_rng.mpr
  change ContinuousAt (fun M => (-q⁻¹) • (Complex.I • quatMatrix (radial (matrixQuat M)))) U
  exact (continuousAt_const (y := -q⁻¹)).smul ((continuousAt_const (y := Complex.I)).smul hf)

end SeedCore.V5.BchA

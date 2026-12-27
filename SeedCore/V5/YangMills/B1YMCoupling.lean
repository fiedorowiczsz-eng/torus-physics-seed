import SeedCore.V5.YangMills.B1YMJR
set_option autoImplicit false
set_option maxHeartbeats 350000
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
open Metric
open scoped Matrix.Norms.Frobenius

/-! Dwa źródła lokalne fermionów i oszacowanie energii JR. Część
z masą i skokami nie zależy od Higgsa, a wkład Yukawy jest liniowy. -/

def chargeFunctional (X : IsoSpinor) : Color →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => -(jrInner X (isoActSpinor K.val X)).re
      map_add' := by
        intro A B
        rw [Submodule.coe_add, actSpinor_add, jrInner_add, Complex.add_re, neg_add]
      map_smul' := by
        intro c A
        rw [Submodule.coe_smul, ← Complex.coe_smul c, actSpinor_smul, jrInner_smul]
        simp }

def charge (X : IsoSpinor) : Color := colorDual.symm (chargeFunctional X)

theorem charge_pair (X : IsoSpinor) (K : Color) :
    trPair (charge X).val K.val = -(jrInner X (isoActSpinor K.val X)).re := by
  rw [← colorDual_apply, charge, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem charge_seed (u : SeedPair) (q : ℝ) (X : IsoSpinor) :
    q * trPair (charge X).val (fromSeed u).val = jrChargeDensity u q X := by
  rw [charge_pair, jrChargeDensity, mul_neg, neg_mul]
  rfl

theorem charge_gauge {G : Mat2} (h : IsUnitaryMat G) (X : IsoSpinor) :
    charge (isoActSpinor G X) = adj h (charge X) := by
  apply color_ext
  intro K
  change _ = trPair (G * (charge X).val * Gᴴ) K.val
  let L := adj (isUnitaryMat_conjTranspose h) K
  have he : L.val = Gᴴ * K.val * G := by
    change Gᴴ * K.val * Gᴴᴴ = _
    rw [conjTranspose_conjTranspose]
  rw [trPair_adjoint, ← he, charge_pair, charge_pair, he, actSpinor_mul,
    actSpinor_mul, jrInner_adj Gᴴ, conjTranspose_conjTranspose]

/-- Lokalna odpowiedź chiralna w kierunku K. -/
def yukawaSource (c : Couplings) (X : IsoSpinor) (K : Color) : ℝ :=
  c.gY * (jrInner X (isoActSpinor K.val (onSpin axial X))).re

theorem onsite_shift (c : Couplings) (A K : Color) (X : IsoSpinor) (t : ℝ) :
    (jrInner X (onsite c.m c.r c.gY (A.val + t • K.val) X)).re =
    (jrInner X (onsite c.m c.r c.gY A.val X)).re + t * yukawaSource c X K := by
  rw [← Complex.coe_smul t]
  simp only [yukawaSource, onsite, actSpinor_add, actSpinor_smul, jrInner_add, jrInner_smul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable {n : Fin 3 → ℕ}

theorem onsite_affine (c : Couplings) (A : Color) (X : IsoSpinor) (d : ℝ) :
    (jrInner X (onsite c.m c.r c.gY (d • A.val) X)).re =
    (jrInner X (onsite c.m c.r c.gY 0 X)).re +
      d * ((jrInner X (onsite c.m c.r c.gY A.val X)).re -
        (jrInner X (onsite c.m c.r c.gY 0 X)).re) := by
  have hr (r : ℝ) :
      (jrInner X (onsite c.m c.r c.gY (r • A.val) X)).re =
      (jrInner X (onsite c.m c.r c.gY 0 X)).re + r * yukawaSource c X A := by
    simpa only [Submodule.coe_zero, zero_add] using onsite_shift c 0 A X r
  have he := hr 1
  rw [one_smul, one_mul] at he
  rw [hr, he]
  ring

variable [∀ a, NeZero (n a)]

theorem matter_affine (c : Couplings) (U : Links n) (Φ : Scalar n)
    (ψ : DoubletField n) (d : ℝ) :
    matter c (U,d • Φ,ψ) = matter c (U,0,ψ) +
      d * (matter c (U,Φ,ψ) - matter c (U,0,ψ)) := by
  simp only [matter, jrEnergy_decomp, asMatrices, Pi.smul_apply, Submodule.coe_smul,
    Pi.zero_apply, Submodule.coe_zero, onsite_affine, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Oszacowanie jest wspólne dla wszystkich konfiguracji o danym
ograniczeniu normy dubletu. Nie zakłada się żadnej granicy na Φ. -/
theorem matter_lower (c : Couplings) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Fields n,
      ‖w.1‖ ≤ 2 → ‖w.2.2‖ ≤ R → -(B * (2 * ‖w.2.1‖ + 3)) ≤ matter c w := by
  let L : ℝ := max 2 R
  have hl : 2 ≤ L := le_max_left _ _
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fields n) L).exists_bound_of_continuousOn
    (matter_smooth c (k := 1)).continuous.continuousOn
  let B := max M 0
  refine ⟨B,le_max_right _ _,?_⟩
  rintro ⟨U,Φ,ψ⟩ hu hψ
  change ‖U‖ ≤ 2 at hu
  change ‖ψ‖ ≤ R at hψ
  have hb (Y : Scalar n) (hY : ‖Y‖ ≤ 1) : |matter c (U,Y,ψ)| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (hM _ (mem_closedBall_zero_iff.mpr ?_)).trans (le_max_left _ _)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (hu.trans hl) (max_le (by linarith) (hψ.trans (le_max_right _ _)))
  let d := ‖Φ‖ + 1
  have hd : 0 < d := by unfold d; positivity
  let Y := d⁻¹ • Φ
  have hy : ‖Y‖ ≤ 1 := by
    rw [show Y = d⁻¹ • Φ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact (inv_mul_le_iff₀ hd).mpr (by unfold d; linarith)
  have he := matter_affine c U Y ψ d
  rw [show d • Y = Φ from smul_inv_smul₀ hd.ne' Φ] at he
  have h0 := abs_le.mp (hb 0 (by simp))
  have h1 := abs_le.mp (hb Y hy)
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub h0.2 h1.1) hd.le
  change -(B * (2 * ‖Φ‖ + 3)) ≤ matter c (U,Φ,ψ)
  rw [he]
  unfold d at hm ⊢
  linarith


end SeedCore.V5.B1YM

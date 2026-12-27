import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1YMBounds

/-!
The abelian connection can be arbitrarily large.  Compactness is used on
the phase-dressed link V, a unit Higgs ball and a bounded spinor ball.
The Yukawa term is linear in the Higgs variable in both modes.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

open Metric

variable {ι : Type} {n : Fin 3 → ℕ}

theorem unitary_links {s : World n ι} (h : valid s) :
    ∀ a x, IsUnitaryMat (s.1.1.1 a x) :=
  fun a x => adjoint_unitary (h a x)

/-- A phase times an SU(2) link is unitary. Its determinant need not be one. -/
theorem parallel_unitary (q : ℝ) (A : LinkArray n) {U : Links n}
    (hu : ∀ a x, IsUnitaryMat (U a x)) (a : Fin 3) (x : Sites n) :
    IsUnitaryMat (parallelLink q U A a x) := by
  have he := gridLink_unit q A a x
  have hf := mul_eq_one_comm.mp he
  unfold parallelLink IsUnitaryMat
  rw [conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, (hu a x).1,
    smul_smul, hf, one_smul, Matrix.smul_mul, Matrix.mul_smul, (hu a x).2,
    smul_smul, he, one_smul]
  exact ⟨rfl,rfl⟩

theorem mass_linear (b : Mode) : SpinLinear (massOp b) := by
  cases b
  · exact axial_linear
  · exact betaSpin_linear

theorem source_scale (b : Mode) (y : ℝ) (X : IsoSpinor) (K : Color) (r : ℝ) :
    sourceY b y X (r • K) = r * sourceY b y X K := by
  rw [sourceY, sourceY, Submodule.coe_smul, ← Complex.coe_smul r, actSpinor_smul,
    jrInner_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

variable [∀ a, NeZero (n a)]

/-- Independent link, Higgs and spinor arguments for a single flavour. -/
def compactTerm (d : Model ι) (i : ι) (w : Fields n) : ℝ :=
  matter {d.c with gY := 0} (w.1, 0, w.2.2) +
    ∑ x, sourceY d.mode (d.y i) (w.2.2 x) (w.2.1 x)

theorem term_eq (d : Model ι) (w : Config n ι) (i : ι) :
    matterTerm d w i = compactTerm d i (linksAt d w i, w.1.2, w.2.2 i) := by
  simp only [matterTerm, spinH, op, Pi.add_apply, jrInner_add, Complex.add_re,
    Finset.sum_add_distrib, compactTerm, matter, jrEnergy, jrDiracH_hopping, onsite,
    Complex.ofReal_zero, zero_smul, add_zero, onsiteY, sourceY, jrInner_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem term_smooth (d : Model ι) (i : ι) :
    ContDiff ℝ 1 (compactTerm (n := n) d i) := by
  have h₀ : ContDiff ℝ 1 (fun w : Fields n => (w.1, (0 : Scalar n), w.2.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  refine ContDiff.add ((matter_smooth {d.c with gY := 0}).comp h₀)
    (ContDiff.sum fun x _ => ?_)
  have hψ : ContDiff ℝ 1 (fun w : Fields n => w.2.2 x) := by fun_prop
  have hΦ : ContDiff ℝ 1 (fun w : Fields n => (w.2.1 x).val) :=
    colorSpace.subtypeL.contDiff.comp
      (show ContDiff ℝ 1 (fun w : Fields n => w.2.1 x) by fun_prop)
  exact contDiff_const.mul ((jrReal.contDiff.comp hψ).clm_apply
    ((isoTensor.contDiff.comp hΦ).clm_apply
      ((spinMap (mass_linear d.mode)).contDiff.comp hψ)))

theorem term_affine (d : Model ι) (i : ι) (V : Links n) (Φ : Scalar n)
    (ψ : DoubletField n) (r : ℝ) :
    compactTerm d i (V, r • Φ, ψ) = compactTerm d i (V, 0, ψ) +
      r * (compactTerm d i (V, Φ, ψ) - compactTerm d i (V, 0, ψ)) := by
  have h₀ (x : Sites n) : sourceY d.mode (d.y i) (ψ x) 0 = 0 := by
    simpa only [zero_smul, zero_mul] using source_scale d.mode (d.y i) (ψ x) (Φ x) 0
  simp only [compactTerm, Pi.smul_apply, source_scale, Pi.zero_apply, h₀,
    Finset.sum_const_zero, add_zero, ← Finset.mul_sum, add_sub_cancel_left]

/-- A two-sided estimate, uniform in the noncompact connection. -/
theorem term_control (d : Model ι) (i : ι) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (V : Links n) (Φ : Scalar n) (ψ : DoubletField n),
      ‖V‖ ≤ 2 → ‖ψ‖ ≤ R → |compactTerm d i (V, Φ, ψ)| ≤ B * (2 * ‖Φ‖ + 3) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fields n) (max 2 R)).exists_bound_of_continuousOn
    (term_smooth d i).continuous.continuousOn
  let B := max M 0
  refine ⟨B,le_max_right _ _,?_⟩
  intro V Φ ψ hv hp
  have hb (Y : Scalar n) (hy : ‖Y‖ ≤ 1) : |compactTerm d i (V,Y,ψ)| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine (hM _ (mem_closedBall_zero_iff.mpr ?_)).trans (le_max_left _ _)
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (hv.trans (le_max_left _ _))
      (max_le (hy.trans (le_trans (by norm_num) (le_max_left _ _))) (hp.trans (le_max_right _ _)))
  let r := ‖Φ‖ + 1
  have hr : 0 < r := by unfold r; positivity
  let Y := r⁻¹ • Φ
  have hy : ‖Y‖ ≤ 1 := by
    rw [show Y = r⁻¹ • Φ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr (by unfold r; linarith)
  have he := term_affine d i V Y ψ r
  rw [show r • Y = Φ from smul_inv_smul₀ hr.ne' Φ] at he
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hr]
  refine (add_le_add (hb 0 (by simp)) (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (hb Y hy) (hb 0 (by simp)))) hr.le)).trans_eq ?_
  unfold r
  ring

variable [Fintype ι]

theorem matter_control (d : Model ι) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : World n ι, valid s → ‖s.1.2.2‖ ≤ R →
      |d.weight * ∑ i, matterTerm d s.1 i| ≤ B * (2 * ‖s.1.1.2‖ + 3) := by
  choose b hb h using fun i => term_control (n := n) d i R
  refine ⟨d.weight * ∑ i, b i, mul_nonneg d.positive.le
    (Finset.sum_nonneg fun i _ => hb i), ?_⟩
  intro s hu hp
  rw [abs_mul, abs_of_pos d.positive, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) d.positive.le
  rw [term_eq]
  exact h i _ _ _ (links_bound (parallel_unitary (d.Q i) s.1.2.1 (unitary_links hu)))
    ((norm_le_pi_norm s.1.2.2 i).trans hp)

end SeedCore.V5.GrowthU

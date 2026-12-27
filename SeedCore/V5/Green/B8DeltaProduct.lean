import SeedCore.V5.Green.B8DeltaBase
import SeedCore.V5.Green.B8DeltaParts
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Product and dilation identities for the Euclidean Laplacian. The cutoffs
are dilates of one fixed smooth bump, so all derivative bounds are uniform.
-/

set_option autoImplicit false

noncomputable section

open InnerProductSpace Laplacian Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {f g : R3 → ℝ}

theorem along_product (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (v : R3) :
    along v (f * g) = f * along v g + g * along v f := by
  ext x
  rw [along, fderiv_mul (hf.differentiable_one x) (hg.differentiable_one x)]
  rfl

theorem along_twice_product (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (v x : R3) :
    along v (along v (f * g)) x = f x * along v (along v g) x +
      g x * along v (along v f) x + 2 * along v f x * along v g x := by
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg' : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h₁ : ContDiff ℝ 1 (f * along v g) := hf'.mul (along_contDiff hg v)
  have h₂ : ContDiff ℝ 1 (g * along v f) := hg'.mul (along_contDiff hf v)
  rw [along_product hf' hg', along,
    fderiv_add (h₁.differentiable_one x) (h₂.differentiable_one x),
    add_apply]
  change along v (f * along v g) x + along v (g * along v f) x = _
  rw [along_product hf' (along_contDiff hg v), along_product hg' (along_contDiff hf v)]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

theorem laplacian_product (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (x : R3) :
    Δ (f * g) x = f x * Δ g x + g x * Δ f x +
      ∑ i, 2 * along (b i) f x * along (b i) g x := by
  have hfg : ContDiff ℝ 2 (f * g) := hf.mul hg
  rw [laplacian_eq_sum_along b hfg.contDiffAt,
    laplacian_eq_sum_along b hg.contDiffAt, laplacian_eq_sum_along b hf.contDiffAt]
  simp only [along_twice_product hf hg, Finset.sum_add_distrib, Finset.mul_sum]

theorem along_dilation (f : R3 → ℝ) (s : ℝ) (v : R3) :
    along v (fun y ↦ f (s • y)) = fun x ↦ s * along v f (s • x) := by
  funext x
  rw [along, fderiv_comp_smul]
  rfl

theorem along_twice_dilation (hf : ContDiff ℝ 2 f) (s : ℝ) (v x : R3) :
    along v (along v (fun y ↦ f (s • y))) x =
      s ^ 2 * along v (along v f) (s • x) := by
  have hd : DifferentiableAt ℝ (fun y ↦ along v f (s • y)) x :=
    ((along_contDiff hf v).differentiable_one _).comp x (by fun_prop)
  rw [along_dilation, along, fderiv_const_mul hd, fderiv_comp_smul]
  simp only [smul_apply, smul_eq_mul, along]
  ring

theorem laplacian_dilation (hf : ContDiff ℝ 2 f) (s : ℝ) (x : R3) :
    Δ (fun y ↦ f (s • y)) x = s ^ 2 * Δ f (s • x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hd : ContDiff ℝ 2 (fun y ↦ f (s • y)) := by fun_prop
  rw [laplacian_eq_sum_along b hd.contDiffAt, laplacian_eq_sum_along b hf.contDiffAt]
  simp only [along_twice_dilation hf, Finset.mul_sum]

/-- Fixed unit cutoff, identically one on the closed unit ball. -/
def unitCut : ContDiffBump (0 : R3) := ⟨1, 2, by norm_num, by norm_num⟩

def cutoff (R : ℝ) (x : R3) : ℝ := unitCut (R⁻¹ • x)

theorem cutoff_smooth (R : ℝ) : ContDiff ℝ 4 (cutoff R) :=
  unitCut.contDiff.comp (f := fun x : R3 ↦ R⁻¹ • x) (by fun_prop)

variable {R : ℝ} {x : R3}

theorem cutoff_one (hR : 0 < R) (hx : ‖x‖ ≤ R) : cutoff R x = 1 := by
  apply unitCut.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR)]
  change R⁻¹ * ‖x‖ ≤ 1
  rwa [inv_mul_le_iff₀ hR, mul_one]

theorem cutoff_zero (hR : 0 < R) (hx : 2 * R ≤ ‖x‖) : cutoff R x = 0 := by
  apply unitCut.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  change 2 ≤ R⁻¹ * ‖x‖
  rwa [le_inv_mul_iff₀ hR, mul_comm]

theorem cutoff_compact (hR : 0 < R) : HasCompactSupport (cutoff R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R))
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h ↦ hy (cutoff_zero hR h.le)

theorem cutoff_derivative_bounds :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 < R → ∀ x : R3,
      |Δ (cutoff R) x| ≤ B / R ^ 2 ∧
        ∀ v : R3, ‖v‖ = 1 → |along v (cutoff R) x| ≤ B / R := by
  have hf : ContDiff ℝ 2 unitCut := unitCut.contDiff
  have hc := unitCut.hasCompactSupport
  obtain ⟨B₁, h₁⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by norm_num))
  obtain ⟨B₂, h₂⟩ := (laplacian_compact hc).exists_bound_of_continuous
    (laplacian_continuous hf)
  refine ⟨max B₁ B₂, (norm_nonneg _).trans ((h₁ 0).trans (le_max_left _ _)), ?_⟩
  intro R hR x
  constructor
  · have hb := (h₂ (R⁻¹ • x)).trans (le_max_right B₁ _)
    rw [Real.norm_eq_abs] at hb
    unfold cutoff
    rw [laplacian_dilation hf, abs_mul, abs_of_nonneg (sq_nonneg _),
      inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hb (sq_nonneg _)
  · intro v hv
    have hu := (fderiv ℝ unitCut (R⁻¹ • x)).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at hu
    unfold cutoff
    rw [along_dilation, abs_mul, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hu.trans ((h₁ _).trans (le_max_left _ B₂))) hR.le

end SeedCore.V5.B8Delta

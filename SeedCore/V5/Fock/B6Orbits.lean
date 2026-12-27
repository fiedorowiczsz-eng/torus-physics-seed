import SeedCore.V5.Fock.B6Strong
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Sharpness of the regularity of the representation. A rotation may have
arbitrarily large difference quotients on a *fixed* vector of the completed
space. This does not affect the action on any one shell.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir
open Matrix
open SeedCore.V5.B6Cover SeedCore.V5.B6Hilbert
open scoped Topology InnerProductSpace

namespace SeedCore.V5.B6Action


open B6Weights Filter Real

theorem bounded_mul (R S : SO4) : bounded (R * S) = (bounded R).comp (bounded S) := by
  ext x : 1
  rw [ContinuousLinearMap.comp_apply,bounded_apply,map_mul]
  rfl

theorem nowhere_norm_continuous (R : SO4) : ¬ ContinuousAt bounded R := by
  intro hc
  apply discontinuous
  have hp : ContinuousAt (fun S : SO4 => R * S) 1 :=
    continuousAt_const.mul continuousAt_id
  have h : ContinuousAt bounded (R * 1) := by rwa [mul_one]
  have h' := (continuousAt_const (y := bounded R⁻¹)).clm_comp (h.comp hp)
  have he : (fun S : SO4 => (bounded R⁻¹).comp (bounded (R*S))) = bounded := by
    funext S
    rw [← bounded_mul,inv_mul_cancel_left]
  rw [← he]
  exact h'

def difference (k : ℕ) : Hilbert →L[ℂ] Hilbert :=
  (π / (k:ℝ))⁻¹ • (bounded (rotation (π/k)) - bounded 1)

theorem difference_norm (k : ℕ) (hk : k ≠ 0) : ‖difference k‖ = 2 * k / π := by
  rw [difference,norm_smul,two_distance k hk,Real.norm_of_nonneg (by positivity),inv_div]
  ring

theorem rough_vector : ∃ x : Hilbert, ∀ C : ℝ, ∃ k : ℕ, C < ‖difference k x‖ := by
  by_contra! h
  obtain ⟨C,hC⟩ := banach_steinhaus (g := difference) h
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (C * π))
  have hk₀ : 0 < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have hb := hC k
  rw [difference_norm k (by exact_mod_cast hk₀.ne'),div_le_iff₀ pi_pos] at hb
  linarith [(le_max_right _ _).trans_lt hk]

theorem some_orbit_not_differentiable :
    ∃ x : Hilbert, Continuous (fun t => action (rotation t) x) ∧
      ¬ DifferentiableAt ℝ (fun t => action (rotation t) x) 0 := by
  obtain ⟨x,hx⟩ := rough_vector
  have hr : Continuous rotation := continuous_cover.comp
    (clock_continuous.prodMk continuous_const)
  refine ⟨x,(strongly_continuous x).comp hr,?_⟩
  intro hd
  have ht : Tendsto (fun k : ℕ => π / k) atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact (show 0 < π / (k:ℝ) by positivity).ne'
  have hg := hd.hasDerivAt.tendsto_slope_zero.comp ht
  simp only [Function.comp_def,zero_add,rotation_zero] at hg
  have hq : Tendsto (fun k : ℕ => difference k x) atTop
      (𝓝 (deriv (fun t => action (rotation t) x) 0)) := hg
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hq).exists_norm_le
  obtain ⟨k,hk⟩ := hx C
  exact hk.not_ge (hC _ ⟨k,rfl⟩)

end SeedCore.V5.B6Action

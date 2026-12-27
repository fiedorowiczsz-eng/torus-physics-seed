import SeedCore.V5.Green.B8DeltaRenormalized

/-!
The common infinite-lattice subtraction has a finite limit at fixed
physical period and when the physical period grows without bound.
-/

set_option autoImplicit false

noncomputable section

open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {x : R3} {L : ℝ}

theorem finiteKernel_self_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ finiteKernel (k j) 0 / h j - infiniteGreen 0 / h j) l (𝓝 0) := by
  have hp : ∀ᶠ j in l, 0 < h j := hh.eventually self_mem_nhdsWithin
  have hk : Tendsto k l atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [(hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos),
      hL.eventually (eventually_ge_atTop (n : ℝ))] with j hj hnj
    have hu : (n : ℝ) ≤ k j := hnj.trans (mul_le_of_le_one_right (by positivity) hj)
    exact_mod_cast hu
  have hw : Tendsto (fun j ↦ width (k j) * h j) l atTop := by
    refine tendsto_atTop_mono' l ?_ hL
    filter_upwards [hp] with j hj
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hj.le
  refine ((finiteKernel_diagonal_correction.comp hk).div_atTop hw).congr' ?_
  filter_upwards [hp] with j hj
  have ht := width_pos (k j)
  simp only [Function.comp_apply]
  field_simp

theorem finiteKernel_self_periodic (hL : 0 < L) (hk : Tendsto k l atTop) :
    Tendsto (fun j ↦ finiteKernel (k j) 0 / periodMesh L (k j) -
      infiniteGreen 0 / periodMesh L (k j)) l (𝓝 (robinConstant / L)) := by
  refine ((finiteKernel_diagonal_correction.comp hk).div_const L).congr fun j ↦ ?_
  simp only [Function.comp_apply, width, periodMesh]
  field_simp

theorem renormalizedDipole_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (Q : ℝ)
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) :
    Tendsto (fun j ↦ renormalizedDipole (h j) Q (p j) (q j))
      l (𝓝 (-(Q ^ 2) / (4 * π * ‖x‖))) := by
  have he := scaledGreen_tendsto hh hL (fun j ↦ displacement (p j) (q j)) hx hd
  rw [show -(Q ^ 2) / (4 * π * ‖x‖) = Q ^ 2 * (0 - green x) by unfold green; ring]
  simp only [renormalizedDipole_eq]
  exact ((finiteKernel_self_limit hh hL).sub he).const_mul _

theorem renormalizedDipole_periodic (hL : 0 < L) (hk : Tendsto k l atTop) (Q : ℝ)
    (p q : ∀ j, Cube (k j)) (hx : ∀ a, |x a| < L / 2) (hne : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (periodMesh L (k j)) (displacement (p j) (q j))) l (𝓝 x)) :
    Tendsto (fun j ↦ renormalizedDipole (periodMesh L (k j)) Q (p j) (q j))
      l (𝓝 (Q ^ 2 * (robinConstant / L - torusGreen L x))) := by
  have he := scaledGreen_torus_tendsto hL hx hne hk (fun j ↦ displacement (p j) (q j)) hd
  simp only [renormalizedDipole_eq]
  exact ((finiteKernel_self_periodic hL hk).sub he).const_mul _

end SeedCore.V5.B8Delta

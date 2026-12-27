import SeedCore.V5.Green.B8DeltaPointwise
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
The uniform limit outside the pole and the direction-independent
asymptotic formula in lattice units. Here r is the Euclidean length of
the centered integer representative, and the period is k+1.
-/

set_option autoImplicit false

noncomputable section

open Filter Real Metric Set Asymptotics
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ}

/-- Uniform free-space limit on every fixed compact set avoiding zero. -/
theorem scaledGreen_uniform (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    {S : Set R3} (hS : IsCompact S) (h₀ : (0 : R3) ∉ S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ i : Cube (k j), grid (h j) i ∈ S →
      |scaledGreen (h j) i - green (grid (h j) i)| < ε := by
  have he (x : S) : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in l, ∀ i : Cube (k j), grid (h j) i ∈ ball (x : R3) δ →
        |scaledGreen (h j) i - green (grid (h j) i)| < ε := by
    have hx : (x : R3) ≠ 0 := fun h ↦ h₀ (h ▸ x.property)
    obtain ⟨δ, hδ, hu⟩ := scaledGreen_near hh hL hx (half_pos hε)
    obtain ⟨η, hη, hv⟩ := Metric.continuousAt_iff.mp (green_continuousAt hx) _ (half_pos hε)
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    filter_upwards [hu] with j hj
    intro i hi
    have hi' := lt_min_iff.mp (mem_ball.mp hi)
    have h₁ := hj i (by rw [← dist_eq_norm]; exact hi'.1)
    have h₂ := hv hi'.2
    rw [Real.dist_eq, abs_lt] at h₂
    rw [abs_lt] at h₁ ⊢
    constructor <;> linarith
  choose δ hδ hu using he
  let U := fun x : S ↦ ball (x : R3) (δ x)
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U (fun _ ↦ isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ _)⟩)
  have he' : ∀ᶠ j in l, ∀ x ∈ t, ∀ i : Cube (k j), grid (h j) i ∈ U x →
      |scaledGreen (h j) i - green (grid (h j) i)| < ε :=
    (eventually_all_finset t).mpr fun x _ ↦ hu x
  filter_upwards [he'] with j hj
  intro i hi
  obtain ⟨x, hx, hi'⟩ := mem_iUnion₂.mp (ht hi)
  exact hj x hx i hi'

theorem norm_grid_rescale (h : ℝ) {k : ℕ} (i : Cube k) :
    ‖grid h i‖ = |h| * ‖grid 1 i‖ := by
  have he : grid h i = h • grid 1 i := by
    ext a
    exact grid_rescale h i a
  rw [he, norm_smul, Real.norm_eq_abs]

/-- Every sequence of centered lattice displacements whose lengths diverge
while remaining negligible relative to the period. No direction is fixed. -/
theorem pointGreen_radial_limit (i : ∀ j, Cube (k j))
    (hr : Tendsto (fun j ↦ ‖grid 1 (i j)‖) l atTop)
    (hL : Tendsto (fun j ↦ (k j : ℝ) / ‖grid 1 (i j)‖) l atTop) :
    Tendsto (fun j ↦ ‖grid 1 (i j)‖ * pointGreen (k j) (i j)) l (𝓝 (1 / (4 * π))) := by
  let d := fun j ↦ 1 / ‖grid 1 (i j)‖
  have hp := hr.eventually (eventually_gt_atTop (0 : ℝ))
  have hd : Tendsto d l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr.const_div_atTop 1, ?_⟩
    filter_upwards [hp] with j hj
    exact one_div_pos.mpr hj
  have hL' : Tendsto (fun j ↦ (k j : ℝ) * d j) l atTop := by
    simp only [d, one_div, ← div_eq_mul_inv]
    exact hL
  have h₀ : (0 : R3) ∉ sphere (0 : R3) 1 := by simp
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hu := scaledGreen_uniform hd hL' (isCompact_sphere _ _) h₀ hε
  filter_upwards [hp, hu] with j hj hu'
  change 0 < ‖grid 1 (i j)‖ at hj
  have hn : ‖grid (d j) (i j)‖ = 1 := by
    rw [norm_grid_rescale, abs_of_pos (one_div_pos.mpr hj)]
    exact one_div_mul_cancel hj.ne'
  have he := hu' (i j) (by rw [mem_sphere, dist_zero_right, hn])
  rw [green, hn, mul_one, scaledGreen, show d j = 1 / ‖grid 1 (i j)‖ from rfl,
    one_div ‖grid 1 (i j)‖, div_inv_eq_mul, mul_comm (pointGreen _ _)] at he
  rw [Real.dist_eq]
  exact he

/-- SEED point Green asymptotics in the usual equivalence notation. -/
theorem pointGreen_asymptotic (i : ∀ j, Cube (k j))
    (hr : Tendsto (fun j ↦ ‖grid 1 (i j)‖) l atTop)
    (hL : Tendsto (fun j ↦ (k j : ℝ) / ‖grid 1 (i j)‖) l atTop) :
    (fun j ↦ pointGreen (k j) (i j)) ~[l] (fun j ↦ 1 / (4 * π * ‖grid 1 (i j)‖)) := by
  have hp : ∀ᶠ j in l, 1 / (4 * π * ‖grid 1 (i j)‖) ≠ 0 := by
    filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ))] with j hj
    change 0 < ‖grid 1 (i j)‖ at hj
    positivity
  rw [isEquivalent_iff_tendsto_one hp]
  have ht := (pointGreen_radial_limit i hr hL).const_mul (4 * π)
  rw [mul_one_div_cancel (by positivity : 4 * π ≠ 0)] at ht
  exact ht.congr' (Eventually.of_forall fun j ↦ by
    simp only [Pi.div_apply, one_div, div_inv_eq_mul]
    ring)

end SeedCore.V5.B8Delta

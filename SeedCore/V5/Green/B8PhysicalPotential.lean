import SeedCore.V5.Green.B8PhysicalTestFunctions

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open Metric
variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

def potential (g f : X → ℝ) (x : X) := ∫ y, g y * f (x-y)

theorem shift_envelope (hf : Continuous f) (hs : HasCompactSupport f) (R : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ ∀ x : X, ‖x‖ ≤ R →
      (∀ y : X, y ∉ ball 0 B → f (x-y) = 0) ∧ ∀ y : X, ‖f (x-y)‖ ≤ C := by
  obtain ⟨b,hb⟩ := hs.isCompact.isBounded.subset_ball (0:X)
  obtain ⟨c,hc⟩ := hs.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max (R+b) 1,max c 0,zero_lt_one.trans_le (le_max_right _ _),fun x hx => ⟨?_,?_⟩⟩
  · intro y hy
    by_contra hn
    have hh := mem_ball_zero_iff.mp (hb (subset_closure (show x-y ∈ Function.support f from hn)))
    apply hy
    rw [mem_ball_zero_iff]
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have ht := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at ht
    linarith
  · intro y
    by_cases hn : f (x-y) = 0
    · simp [hn]
    exact (hc _ (subset_closure (show x-y ∈ Function.support f from hn))).trans (le_max_left _ _)

/-- The integration uses the actual cell averages of the translated
charge density, with no samples of a singular continuous kernel. -/
theorem potential_uniform (H : Refinement N h) (hf : Continuous f)
    (hs : HasCompactSupport f) (R : ℝ) :
    TendstoUniformlyOn (fun j => potential (cell (N j) (h j)) f)
      (potential coulomb f) atTop (closedBall 0 R) := by
  obtain ⟨B,C,hB,hbc⟩ := shift_envelope hf hs R
  have hi := (local_power H hB zero_lt_one (by norm_num)).const_mul C
  simp only [Real.rpow_one,mul_zero] at hi
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hi.eventually (gt_mem_nhds hε)] with j hj
  intro x hx
  obtain ⟨hz,hb⟩ := hbc x (mem_closedBall_zero_iff.mp hx)
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (weak_bound (N j) (h j) hB
    (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable hz (fun y _ => hb y)) hj

end SeedCore.V5.B8PhysicalGreen

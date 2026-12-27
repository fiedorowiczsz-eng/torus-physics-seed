import SeedCore.V5.Green.B8BoxConvergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian Metric

/-- Uniform recovery of all compact tests from their negative Laplacian,
on every node in one physical period. -/
def Inverts (N : ℕ → ℕ) (h : ℕ → ℝ) :=
  ∀ f : X → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ box (N j+1),
      |solve (N j) (h j) (fun x => -Δ f x) z - f (position (h j) z)| < ε

theorem node_bound {N : ℕ} {h : ℝ} (hh : 0 < h) {z : Site} (hz : z ∈ box (N+1)) :
    ‖position h z‖ ≤ ((N+1:ℕ):ℝ)*h := by
  rw [show ((N+1:ℕ):ℝ)*h = 2 * (((N+1:ℕ):ℝ)*h / 2) by ring]
  apply norm_two
  intro i
  change |h * (z i : ℝ)| ≤ _
  rw [abs_mul,abs_of_pos hh]
  linarith [mul_le_mul_of_nonneg_left (hz i) hh.le]

theorem some_nonpos (N : ℕ) (h : ℝ) (g : X → ℝ) :
    ∃ z ∈ box (N+1), solve N h g z ≤ 0 := by
  by_contra! hpos
  let u := lapGreen (n := cube (N+1)) (B8Green.centre (density N h g))
  have ha (v : Grid (N+1)) : 0 < h^2 * u v := by
    have hh := hpos _ (reduced N (indices v))
    rw [solve,same_site,wrap_indices] at hh
    exact hh
  have he : 0 < ∑ v, h^2 * u v :=
    Finset.sum_pos (fun v _ => ha v) Finset.univ_nonempty
  rw [← Finset.mul_sum,show (∑ v, u v) = 0 from sum_lapGreen _,mul_zero] at he
  exact lt_irrefl _ he

theorem width_forced {N : ℕ → ℕ} {h : ℕ → ℝ} (hp : ∀ᶠ j in atTop, 0 < h j)
    (hi : Inverts N h) : Tendsto (fun j => (((N j+1:ℕ):ℝ)*h j)) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  let B := max R 1
  let ψ : ContDiffBump (0 : X) := ⟨B,B+1,zero_lt_one.trans_le (le_max_right _ _),lt_add_one _⟩
  filter_upwards [hp,hi ψ ψ.contDiff ψ.hasCompactSupport 1 one_pos] with j hj hv
  by_contra! hm
  obtain ⟨z,hz,he⟩ := some_nonpos (N j) (h j) (fun x => -Δ (ψ : X → ℝ) x)
  have hc : position (h j) z ∈ closedBall 0 ψ.rIn :=
    mem_closedBall_zero_iff.mpr ((node_bound hj hz).trans (hm.le.trans (le_max_left R 1)))
  have ht := hv z hz
  rw [ψ.one_of_mem_closedBall hc,abs_lt] at ht
  linarith

end SeedCore.V5.B8PhysicalGreen

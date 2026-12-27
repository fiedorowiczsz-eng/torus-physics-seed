import SeedCore.V5.Green.B8PhysicalThreshold
import SeedCore.V5.Green.B8FromLattice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



namespace Tests
open Metric
open scoped ENNReal

open Example

theorem at_two :
    Tendsto (fun j => eLpNorm (cell (N j) (h j) - coulomb) 2
      (volume.restrict (ball 0 1))) atTop (𝓝 0) :=
  local_Lp refines one_pos (by norm_num) (by norm_num) (by norm_num)

theorem at_three (j : ℕ) :
    eLpNorm (cell (N j) (h j) - coulomb) 3 (volume.restrict (ball 0 1)) = ∞ :=
  error_top one_pos _ _ (by norm_num) (by norm_num) (by norm_num)

theorem no_pointwise_at_zero : ¬ Tendsto (fun j => cell (N j) (h j) 0) atTop (𝓝 (coulomb 0)) := by
  intro ht
  obtain ⟨_,h₁,h₂⟩ := ((origin refines).eventually (eventually_ge_atTop (coulomb 0 + 1)) |>.and
    (ht.eventually (gt_mem_nhds (lt_add_one (coulomb 0))))).exists
  exact h₂.not_ge h₁


open InnerProductSpace Laplacian

def bump : ContDiffBump (0 : X) := ⟨1,2,one_pos,by norm_num⟩

theorem at_centre : bump 0 = 1 :=
  bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)

theorem normalized : (∫ x, coulomb x * (-Δ (bump : X → ℝ) x)) = 1 :=
  (fundamental_from_lattice bump bump.contDiff bump.hasCompactSupport).trans at_centre

theorem opposite_sign : (∫ x, coulomb x * Δ (bump : X → ℝ) x) = -1 := by
  have he := normalized
  simp only [mul_neg,integral_neg] at he
  linarith

theorem normalized_discrete :
    Tendsto (fun j => ∫ x, cell (N j) (h j) x * diffOp (h j) bump x)
      atTop (𝓝 1) := by
  simpa only [at_centre] using charge_at_zero refines bump.continuous bump.hasCompactSupport

theorem recovered {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : Site, ‖position (h j) z‖ ≤ 1 →
      |solve (N j) (h j) (fun x => -Δ (bump : X → ℝ) x) z - 1| < ε := by
  filter_upwards [grid_recovers refines bump.contDiff bump.hasCompactSupport 1 hε] with j hj
  intro z hz
  have hm : position (h j) z ∈ closedBall 0 bump.rIn := mem_closedBall_zero_iff.mpr hz
  have he := hj z hz
  rwa [bump.one_of_mem_closedBall hm] at he

end Tests

end SeedCore.V5.B8PhysicalGreen

import SeedCore.V5.Green.B8PeriodicTail
import SeedCore.V5.Green.B8FromLattice
import SeedCore.V5.Green.B8PhysicalThreshold

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open Metric InnerProductSpace Laplacian
variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

/-- The averaged source solve is uniform in the entire physical period,
including the edges and corners. Observation points need not be grid nodes. -/
theorem entire_box (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : X, Centered (N j) (h j) x →
      |potential (cell (N j) (h j)) f x - potential coulomb f x| < ε := by
  obtain ⟨b,hb⟩ := hs.isCompact.isBounded.subset_ball (0:X)
  let B := max b 0
  have hp : 0 ≤ B := le_max_right _ _
  have hs₁ (y : X) (hy : f y ≠ 0) : ‖y‖ ≤ B :=
    (mem_ball_zero_iff.mp (hb (subset_closure (show y ∈ Function.support f from hy)))).le.trans
      (le_max_left _ _)
  let L := ∫ y, ‖f y‖
  have ha (a : ℝ) : ∀ᶠ R : ℝ in atTop, a/R * L < ε/2 := by
    have hh := ((tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop a).mul_const L
    rw [zero_mul] at hh
    exact hh.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨R,hr,h₀,h₁⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((ha farConstant).and (ha (1/(4*π))))).exists
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hs
  have he := Metric.tendstoUniformlyOn_iff.mp (potential_uniform H hf hs (2*(R+B))) ε hε
  filter_upwards [H.mesh.eventually self_mem_nhdsWithin,
    H.sides.eventually (eventually_ge_atTop R),
    (size H).eventually (eventually_ge_atTop 3),he] with j hj hv hn hu
  intro x hx
  rcases le_total ‖x‖ (2*(R+B)) with hn' | hn'
  · rw [← Real.dist_eq,dist_comm]
    exact hu _ (mem_closedBall_zero_iff.mpr hn')
  have h4 : 4 ≤ ((N j+1:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ N j+1 by omega)
  have hc := (lattice_far hi hs₁ (mem_Ioi.mp hj) h4 hr hv hx hn').trans_lt h₀
  have hd := (coulomb_far hi hs₁ hr (x := x) (by linarith)).trans_lt h₁
  exact (abs_sub _ _).trans_lt (by linarith)

theorem whole_grid (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z ∈ box (N j+1), |solve (N j) (h j) f z -
      potential coulomb f (position (h j) z)| < ε := by
  filter_upwards [H.mesh.eventually self_mem_nhdsWithin,entire_box H hf hs hε] with j hj hx
  intro z hz
  have hp : 0 < h j := hj
  rw [one_grid _ hp (hf.integrable_of_hasCompactSupport hs)]
  apply hx
  intro i
  change |h j * (z i:ℝ)| ≤ _
  rw [abs_mul,abs_of_pos hp]
  linarith [mul_le_mul_of_nonneg_left (hz i) hp.le]

theorem invert_period (H : Refinement N h) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z ∈ box (N j+1), |solve (N j) (h j) (fun x => -Δ f x) z -
      f (position (h j) z)| < ε := by
  simpa only [fundamental_inverse fundamental_from_lattice hf hs] using
    whole_grid H (lap_continuous hf) (lap_compact hs) hε

end SeedCore.V5.B8PhysicalGreen

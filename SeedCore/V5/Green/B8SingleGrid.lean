import SeedCore.V5.Green.B8Binning

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open B8Green (centre point point_mass lapGreen_centre_convolution kernel_real)
open Metric
variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

def solve (N : ℕ) (h : ℝ) (f : X → ℝ) (z : Site) :=
  h^2 * lapGreen (n := cube (N+1)) (centre (density N h f)) (wrap (N+1) z)

/-- One finite-volume right hand side serves every observation site. -/
theorem one_grid (N : ℕ) {h : ℝ} (hh : 0 < h) (hf : Integrable f) (z : Site) :
    solve N h f z = potential (cell N h) f (position h z) := by
  let w := wrap (N+1) z
  let K := lapGreen (n := cube (N+1)) (charge (N+1))
  have he : lapGreen (n := cube (N+1)) (centre (density N h f)) w =
      ∑ y, density N h f y * K (w-y) := by
    have hc := congrArg Complex.re
      (lapGreen_centre_convolution (n := cube (N+1)) (density N h f) w)
    simp only [kernel_real,Complex.ofReal_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,
      zero_mul,sub_zero] at hc
    simpa only [K,same_charge] using hc
  change h^2 * lapGreen (n := cube (N+1)) (centre (density N h f)) w = _
  rw [he,Finset.mul_sum,potential,← integral_sub_left_eq_self _ volume (position h z)]
  calc
    _ = ∑ y : Grid (N+1), ∫ x, K (w-y) / h * part N h y f x := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [density,integral_const_mul]
      field_simp
    _ = _ := by
      rw [← integral_finsetSum _ (fun y _ => (part_integrable hf _ _ y).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [sub_sub_cancel,translate N hh,part,mul_ite,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rfl

theorem grid_limit (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ z : Site, ‖position (h j) z‖ ≤ R →
      |solve (N j) (h j) f z - potential coulomb f (position (h j) z)| < ε := by
  have hh := Metric.tendstoUniformlyOn_iff.mp (potential_uniform H hf hs R) ε hε
  filter_upwards [hh,H.mesh.eventually self_mem_nhdsWithin] with j hj ht
  intro z hz
  rw [one_grid _ (mem_Ioi.mp ht) (hf.integrable_of_hasCompactSupport hs),
    ← Real.dist_eq,dist_comm]
  exact hj _ (mem_closedBall_zero_iff.mpr hz)

end SeedCore.V5.B8PhysicalGreen

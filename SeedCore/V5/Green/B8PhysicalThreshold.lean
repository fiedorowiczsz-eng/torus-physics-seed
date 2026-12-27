import SeedCore.V5.Green.B8PhysicalLimit

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open Metric
open scoped ENNReal

variable {N : ℕ → ℕ} {h : ℕ → ℝ} {R : ℝ} {p : ℝ≥0∞}

theorem size (H : Refinement N h) : Tendsto N atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [H.sides.eventually (eventually_ge_atTop ((m:ℝ)+1)),
    (H.mesh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with j hj hh
  have he := hj.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hh.le)
  rw [Nat.cast_add,Nat.cast_one] at he
  exact_mod_cast (le_of_add_le_add_right he)

theorem origin (H : Refinement N h) :
    Tendsto (fun j => cell (N j) (h j) 0) atTop atTop := by
  have hp : (0:ℝ) < (infiniteGreen 0).re :=
    lt_of_lt_of_le (by norm_num) infiniteGreen_origin_lower
  have hf := ((lapGreen_infinite_volume_real 0).comp (size H)).pos_mul_atTop hp
    (tendsto_inv_nhdsGT_zero.comp H.mesh)
  refine hf.congr fun j => ?_
  have hz : siteAt (h j) (fun i => (0:X) i) = 0 := by ext i; simp [siteAt]
  rw [cell,hz,div_eq_mul_inv]
  rfl

theorem sharp (H : Refinement N h) (hR : 0 < R) (hp : p ≠ 0) (hf : p ≠ ∞) :
    Tendsto (fun j => eLpNorm (cell (N j) (h j) - coulomb) p
      (volume.restrict (ball 0 R))) atTop (𝓝 0) ↔ p.toReal < 3 := by
  refine ⟨fun ht => ?_,local_Lp H hR hp hf⟩
  by_contra! hge
  have he : Tendsto (fun j => eLpNorm (cell (N j) (h j) - coulomb) p
      (volume.restrict (ball 0 R))) atTop (𝓝 ∞) :=
    tendsto_const_nhds.congr fun j => (error_top hR _ _ hp hf hge).symm
  exact ENNReal.zero_ne_top (tendsto_nhds_unique ht he)


end SeedCore.V5.B8PhysicalGreen

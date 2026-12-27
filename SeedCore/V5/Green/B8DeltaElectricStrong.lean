import SeedCore.V5.Green.B8DeltaElectricCells
import SeedCore.V5.Green.B8DeltaElectricLimit
import SeedCore.V5.Green.B8DeltaStrong

/-!
Almost-everywhere and strong local convergence of the SEED link field
on the full Euclidean domain. Dominated convergence is applied on the
two physical mesh parameters and then transferred to arbitrary filters.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology ENNReal

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {S : Set R3} {x : R3}

theorem cellElectric_tendsto (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (hx : x ≠ 0) :
    Tendsto (fun j ↦ cellElectric (k j) (h j) x) l (𝓝 (coulombField x)) := by
  classical
  have he (j : α) : ∃ i : Cube (k j), (∃ i : Cube (k j), x ∈ cell (h j) i) → x ∈ cell (h j) i := by
    by_cases hj : ∃ i : Cube (k j), x ∈ cell (h j) i
    · exact ⟨hj.choose, fun _ ↦ hj.choose_spec⟩
    · exact ⟨center _, fun hu ↦ (hj hu).elim⟩
  choose i hi using he
  have ht : ∀ᶠ j in l, 0 < h j ∧ x ∈ cell (h j) (i j) := by
    filter_upwards [hh.eventually self_mem_nhdsWithin,
      (half_width_tendsto hh hL).eventually (eventually_ge_atTop ‖x‖)] with j hj hkj
    exact ⟨hj, hi j (cell_exists hj hkj)⟩
  have hd : Tendsto (fun j ↦ grid (h j) (displacement (center (k j)) (i j))) l (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [ht, (hh.mono_right nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (half_pos hε))] with j hj hs
    rw [displacement, sub_self, zero_add, dist_eq_norm]
    exact (cell_distance hj.1 hj.2).trans_lt (by linarith)
  refine (electricVector_tendsto hh hL (fun j ↦ center (k j)) i hx hd).congr' ?_
  filter_upwards [ht] with j hj
  exact (cellElectric_eq hj.1 hj.2).symm

theorem cellElectric_power_limit_countable [l.IsCountablyGenerated]
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hS : IsCompact S) {p : ℝ} (hp : 0 < p) (hq : p < 3 / 2) :
    Tendsto (fun j ↦ ∫ x in S, ‖cellElectric (k j) (h j) x - coulombField x‖ ^ p) l (𝓝 0) := by
  let C := 2 * electricBound + 1 / (4 * π)
  have hc : 0 < C := by have hu := electricBound_pos; unfold C; positivity
  let F := fun j x ↦ ‖cellElectric (k j) (h j) x - coulombField x‖ ^ p
  let g := fun x : R3 ↦ C ^ p * ‖x‖ ^ (-(2 * p))
  have hi : Integrable g (volume.restrict S) :=
    integrableOn_inverse_power hS (by linarith : 2 * p < 3) (Real.rpow_nonneg hc.le p)
  have hm (j : α) : AEStronglyMeasurable (F j) (volume.restrict S) := by
    have hu := measurable_cellElectric (k j) (h j)
    have hv := coulombField_measurable
    exact (show Measurable (F j) by unfold F; fun_prop).aestronglyMeasurable
  have hb : ∀ᶠ j in l, ∀ᵐ y ∂volume.restrict S, ‖F j y‖ ≤ g y := by
    filter_upwards [hh.eventually self_mem_nhdsWithin] with j hj
    filter_upwards [(volume.restrict S).ae_ne (0 : R3)] with y hy
    unfold F g
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      Real.rpow_neg (norm_nonneg y), Real.rpow_mul (norm_nonneg y), Real.rpow_two,
      ← div_eq_mul_inv, ← Real.div_rpow hc.le (sq_nonneg _) p]
    exact Real.rpow_le_rpow (norm_nonneg _) (cellElectric_error_bound (k j) hj hy) hp.le
  have ht : ∀ᵐ y ∂volume.restrict S, Tendsto (fun j ↦ F j y) l (𝓝 (0 : ℝ)) := by
    filter_upwards [(volume.restrict S).ae_ne (0 : R3)] with y hy
    have he := ((cellElectric_tendsto hh hL hy).sub (tendsto_const_nhds (x := coulombField y))).norm
    rw [sub_self, norm_zero] at he
    exact he.rpow_const_nhds_zero hp
  have he := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun _ ↦ (0 : ℝ)) g (Eventually.of_forall hm) hb hi ht
  rw [integral_zero] at he
  exact he

theorem cellElectric_power_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hS : IsCompact S) {p : ℝ} (hp : 0 < p) (hq : p < 3 / 2) :
    Tendsto (fun j ↦ ∫ x in S, ‖cellElectric (k j) (h j) x - coulombField x‖ ^ p) l (𝓝 0) := by
  have : expandingMeshes.IsCountablyGenerated := expandingMeshes_countable
  have he := (cellElectric_power_limit_countable (k := Prod.fst) expandingMeshes_mesh
    expandingMeshes_volume hS hp hq).comp (tendsto_expandingMeshes hh hL)
  simpa only [Function.comp_def] using he

theorem cellElectric_tendsto_Lp (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hS : IsCompact S) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) (ht : p ≠ ∞)
    (hq : p.toReal < 3 / 2) :
    Tendsto (fun j ↦ ((memLp_cellElectric (k j) (h j) p).restrict S).toLp
      (cellElectric (k j) (h j))) l
      (𝓝 ((memLp_coulombField_compact hS hp ht hq).toLp coulombField)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu := cellElectric_power_limit hh hL hS (ENNReal.toReal_pos hp ht) hq
  refine (hu.rpow_const_nhds_zero (inv_pos.mpr (ENNReal.toReal_pos hp ht))).congr'
    (Eventually.of_forall fun j ↦ ?_)
  have hm := ((memLp_cellElectric (k j) (h j) p).restrict S).sub
    (memLp_coulombField_compact hS hp ht hq)
  change _ = ‖hm.toLp _‖
  simp only [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp ht hm.aestronglyMeasurable, Pi.sub_apply]

theorem cellElectric_tendsto_L1 (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (hS : IsCompact S) :
    Tendsto (fun j ↦ ((memLp_cellElectric (k j) (h j) 1).restrict S).toLp
      (cellElectric (k j) (h j))) l
      (𝓝 ((memLp_coulombField_compact hS (p := 1) one_ne_zero ENNReal.one_ne_top
        (by norm_num)).toLp coulombField)) :=
  cellElectric_tendsto_Lp hh hL hS one_ne_zero ENNReal.one_ne_top (by norm_num)

end SeedCore.V5.B8Delta

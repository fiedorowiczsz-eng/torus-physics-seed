import SeedCore.V5.Green.B8DeltaCells
import SeedCore.V5.Green.B8DeltaMass

/-!
One radial majorant for the discrete fourth-power sum and the squared
error of interpolation. Its integral is exactly 4π times the mesh.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real Set
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {h : ℝ} {k : ℕ}

def meshWeight (h : ℝ) (x : R3) := h ^ 2 / (‖x‖ ^ 2 * (‖x‖ + h) ^ 2)

theorem meshWeight_nonneg (h : ℝ) (x : R3) : 0 ≤ meshWeight h x := by
  unfold meshWeight
  positivity

theorem integral_meshWeight (hh : 0 < h) : (∫ x, meshWeight h x) = 4 * π * h := by
  let g := fun t : ℝ ↦ -(h ^ 2) / (t + h)
  have he (t : ℝ) (ht : t ∈ Set.Ici 0) : HasDerivAt g (h ^ 2 / (t + h) ^ 2) t := by
    have hu : 0 ≤ t := ht
    convert (hasDerivAt_const t (-(h ^ 2))).fun_div
      ((hasDerivAt_id' t).add_const h) (by positivity) using 1
    ring
  have ht : Tendsto g atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop h tendsto_id).const_div_atTop _
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (g := g) (g' := fun t ↦ h ^ 2 / (t + h) ^ 2) he (fun _ _ ↦ by positivity) ht
  unfold meshWeight
  rw [integral_radial (fun r ↦ h ^ 2 / (r ^ 2 * (r + h) ^ 2))]
  have hc : EqOn (fun r : ℝ ↦ r ^ 2 * (h ^ 2 / (r ^ 2 * (r + h) ^ 2)))
      (fun r : ℝ ↦ h ^ 2 / (r + h) ^ 2) (Ioi 0) := by
    intro r hr
    have hp : 0 < r := hr
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hc, hi]
  unfold g
  field_simp
  ring

theorem integrable_meshWeight (hh : 0 < h) : Integrable (meshWeight h) volume := by
  by_contra hn
  have he := integral_undef hn
  rw [integral_meshWeight hh] at he
  exact (by positivity : 0 < 4 * π * h).ne' he

def siteRadius (h : ℝ) (i : Cube k) := ‖grid h i‖ + h

theorem siteRadius_pos (hh : 0 < h) (i : Cube k) : 0 < siteRadius h i := by
  unfold siteRadius
  positivity

def siteWeight (h : ℝ) (i : Cube k) := h ^ 4 / siteRadius h i ^ 4

theorem siteWeight_nonneg (h : ℝ) (i : Cube k) : 0 ≤ siteWeight h i := by
  unfold siteWeight
  positivity

theorem cell_weight_bound (hh : 0 < h) (i : Cube k) {x : R3}
    (hx : x ∈ cell h i) (hn : x ≠ 0) :
    h / siteRadius h i ^ 4 ≤ 36 / h * meshWeight h x := by
  have hd := cell_distance hh hx
  have he := norm_sub_norm_le x (grid h i)
  rw [norm_sub_rev] at he
  have hu : ‖x‖ ≤ 2 * siteRadius h i := by
    unfold siteRadius
    linarith [norm_nonneg (grid h i)]
  have hv : ‖x‖ + h ≤ 3 * siteRadius h i := by
    unfold siteRadius
    linarith [norm_nonneg (grid h i)]
  have hp := siteRadius_pos hh i
  have hpos := norm_pos_iff.mpr hn
  calc
    _ = 36 / h * (h ^ 2 / ((2 * siteRadius h i) ^ 2 * (3 * siteRadius h i) ^ 2)) := by
      field_simp
      ring
    _ ≤ _ := by
      unfold meshWeight
      gcongr

theorem siteWeight_sum (hh : 0 < h) (k : ℕ) :
    ∑ i : Cube k, siteWeight h i ≤ 144 * π := by
  let f := fun y : R3 ↦ h / (‖y‖ + h) ^ 4
  have he : (∫ x, cellApprox k h f x) = ∑ i : Cube k, siteWeight h i := by
    rw [integral_cellApprox k hh]
    exact Finset.sum_congr rfl fun i _ ↦ by unfold f siteWeight siteRadius; ring
  rw [← he]
  calc
    _ ≤ ∫ x, 36 / h * meshWeight h x := by
      refine integral_mono_ae (cellApprox_integrable k h f) ((integrable_meshWeight hh).const_mul _) ?_
      filter_upwards [volume.ae_ne (0 : R3)] with x hn
      by_cases hx : ∃ i : Cube k, x ∈ cell h i
      · obtain ⟨i, hi⟩ := hx
        rw [cellApprox_eq hh f hi]
        exact cell_weight_bound hh i hi hn
      · have hz : cellApprox k h f x = 0 := by
          unfold cellApprox cellField
          exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (fun hi ↦ hx ⟨i, hi⟩) _
        rw [hz]
        exact mul_nonneg (by positivity) (meshWeight_nonneg h x)
    _ = _ := by rw [integral_const_mul, integral_meshWeight hh]; field_simp; ring

end SeedCore.V5.B8Delta

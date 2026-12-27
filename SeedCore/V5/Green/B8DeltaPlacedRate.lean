import SeedCore.V5.Green.B8DeltaPlacedDistance
import SeedCore.V5.Green.B8DeltaErrorExtrema

/-!
Fixing the placement gives one coefficient along the whole sequence,
with a uniform O(1/N) error in the ratio. Centering the samples reduces
this coefficient for even N, and is already the original convention for
odd N. All statements use unmodified point values of the SEED inverse.
-/

set_option autoImplicit false

noncomputable section

open Real Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem errorCoefficient_min (d : Fin 2) : errorCoefficient 0 ≤ errorCoefficient d := by
  fin_cases d
  · exact le_rfl
  · exact errorCoefficient_strict.le

theorem placedDistance_mesh_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin 2, ∀ k : ℕ, 8 ≤ width k → ∀ h : ℝ, 0 < h →
      |placedDistance d k h / √h - errorCoefficient d| ≤ C / width k := by
  obtain ⟨D, hd, hD⟩ := placedDistance_unit_squared_rate
  have hc := errorCoefficient_pos 0
  refine ⟨D / errorCoefficient 0, by positivity, ?_⟩
  intro d k hk h hh
  have hp := width_pos k
  have hu : 0 ≤ placedDistance d k 1 := Real.sqrt_nonneg _
  have hv := errorCoefficient_min d
  rw [placedDistance_dilation hh, mul_div_cancel_left₀ _ (by positivity)]
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ ≤ (placedDistance d k 1 + errorCoefficient d) *
        |placedDistance d k 1 - errorCoefficient d| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = |placedDistance d k 1 ^ 2 - errorCoefficient d ^ 2| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ placedDistance d k 1 + errorCoefficient d)]
    _ ≤ D / width k := (hD d k hk).2.1
    _ = _ := by field_simp

theorem torusKernelError_parity_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin 2, ∀ n : ℕ, 8 ≤ width (parityIndex d n) →
      ∀ L : ℝ, 0 < L →
      |torusKernelError L (parityIndex d n) / √(periodMesh L (parityIndex d n)) -
        errorCoefficient d| ≤ C / width (parityIndex d n) := by
  obtain ⟨C, hc, hC⟩ := placedDistance_mesh_rate
  refine ⟨C, hc, ?_⟩
  intro d n hk L hL
  have he := hC d _ hk _ (periodMesh_pos hL (parityIndex d n))
  rw [placedDistance_parity (periodMesh_pos hL _),
    show width (parityIndex d n) * periodMesh L (parityIndex d n) = L from periodMesh_width L _] at he
  exact he

theorem placedDistance_ratio_limit {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ}
    (d : Fin 2) (hk : Tendsto k l atTop) (hh : ∀ᶠ j in l, 0 < h j) :
    Tendsto (fun j ↦ placedDistance d (k j) (h j) / √(h j)) l (𝓝 (errorCoefficient d)) := by
  obtain ⟨C, _, hC⟩ := placedDistance_mesh_rate
  have hw := width_tendsto.comp hk
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hh, hw.eventually (eventually_ge_atTop (8 : ℝ)),
    (hw.const_div_atTop C).eventually (gt_mem_nhds hε)] with j hj h₁ h₂
  rw [Real.dist_eq]
  exact (hC d _ h₁ _ hj).trans_lt h₂

theorem placedDistance_centered_lt :
    ∀ᶠ k in atTop, ∀ h : ℝ, 0 < h → placedDistance 0 k h < placedDistance 1 k h := by
  have hu (d : Fin 2) : Tendsto (fun k ↦ placedDistance d k 1) atTop (𝓝 (errorCoefficient d)) := by
    simpa only [Real.sqrt_one, div_one, id_eq] using placedDistance_ratio_limit
      (h := fun _ : ℕ ↦ 1) d tendsto_id (Eventually.of_forall fun _ ↦ one_pos)
  filter_upwards [(hu 0).eventually_lt (hu 1) errorCoefficient_strict]
    with k hk
  intro h hh
  rw [placedDistance_dilation hh, placedDistance_dilation hh]
  exact mul_lt_mul_of_pos_left hk (by positivity)

theorem even_width_centering_improves :
    ∀ᶠ n in atTop, ∀ L : ℝ, 0 < L →
      placedDistance 0 (2 * n + 1) (periodMesh L (2 * n + 1)) < torusKernelError L (2 * n + 1) := by
  filter_upwards [(parityIndex_tendsto 1).eventually placedDistance_centered_lt] with n hn
  intro L hL
  have he := hn _ (periodMesh_pos hL (parityIndex 1 n))
  rw [placedDistance_parity (periodMesh_pos hL _),
    show width (parityIndex 1 n) * periodMesh L (parityIndex 1 n) = L from periodMesh_width L _] at he
  exact he

end SeedCore.V5.B8Delta

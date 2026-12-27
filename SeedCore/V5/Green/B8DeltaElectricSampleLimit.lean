import SeedCore.V5.Green.B8DeltaElectricSample
import SeedCore.V5.Green.B8DeltaElectricWeak
import SeedCore.V5.Green.B8DeltaElectricStrong

/-!
Convergence of the unmodified atomic SEED link samples on compactly
supported continuous tests. Taking a classical derivative of a C¹ test
gives the point charge in the limit, including complex-valued tests.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter α} {k : α → ℕ} {h : α → ℝ} {φ : R3 → F} {x : R3}

theorem linkCell_tendsto (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (a : Fin 3)
    (hφ : Continuous φ) (hx : x ≠ 0) :
    Tendsto (fun j ↦ linkCell (k j) (h j) a φ x) l (𝓝 (coulombField x a • φ x)) := by
  let f := fun y : ℝ × R3 ↦ y.1 • φ y.2
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto (fun j ↦ cellElectric (k j) (h j) x a) l (𝓝 (coulombField x a)) :=
    ((show Continuous (fun y : R3 ↦ y a) by fun_prop).tendsto _).comp (cellElectric_tendsto hh hL hx)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (x := (coulombField x a, x))) ε hε
  filter_upwards [hh.eventually self_mem_nhdsWithin, (half_width_tendsto hh hL).eventually
    (eventually_ge_atTop ‖x‖), (hh.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (by positivity : 0 < δ / 3)), Metric.tendsto_nhds.mp ht δ hδ]
    with j hj hk hs hu
  obtain ⟨i, hi⟩ := cell_exists hj hk
  rw [linkCell_eq hj hi]
  apply he (x := (electricLink (h j) (center (k j)) i a, edgeMid (h j) (center (k j)) i a))
  rw [Prod.dist_eq, max_lt_iff]
  rw [cellElectric_eq hj hi] at hu
  refine ⟨hu, ?_⟩
  rw [dist_eq_norm]
  exact (edgeMid_cell_distance hj hi a).trans_lt (by linarith)

variable [CompleteSpace F]

theorem sampledLink_limit_countable [l.IsCountablyGenerated] (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (a : Fin 3)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j ↦ sampledLink (k j) (h j) a φ) l (𝓝 (∫ x, coulombField x a • φ x)) := by
  obtain ⟨R, _, hR⟩ := compact_test_bound hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ
  have hb := (norm_nonneg _).trans (hB 0)
  have he : Tendsto (fun j ↦ ∫ x, linkCell (k j) (h j) a φ x) l
      (𝓝 (∫ x, coulombField x a • φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ electricMajorant (R + 3) x * B)
      (Eventually.of_forall fun j ↦ (integrable_linkCell (k j) (h j) a φ).aestronglyMeasurable) ?_
      ((integrable_electricMajorant _).mul_const B) ?_
    · filter_upwards [hh.eventually self_mem_nhdsWithin,
        (hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos)] with j hj hs
      filter_upwards [volume.ae_ne (0 : R3)] with y hy
      exact linkCell_bound (k j) hj hs a hR hb hB hy
    · filter_upwards [volume.ae_ne (0 : R3)] with y hy
      exact linkCell_tendsto hh hL a hφ hy
  refine he.congr' ?_
  filter_upwards [hh.eventually self_mem_nhdsWithin] with j hj
  exact integral_linkCell (k j) hj a φ

theorem sampledLink_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (a : Fin 3)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j ↦ sampledLink (k j) (h j) a φ) l (𝓝 (∫ x, coulombField x a • φ x)) := by
  have : expandingMeshes.IsCountablyGenerated := expandingMeshes_countable
  have he := (sampledLink_limit_countable (k := Prod.fst) expandingMeshes_mesh
    expandingMeshes_volume a hφ hc).comp (tendsto_expandingMeshes hh hL)
  simpa only [Function.comp_def] using he

theorem sampledLink_gauss (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j ↦ ∑ a, sampledLink (k j) (h j) a (-along (axes a) φ)) l (𝓝 (φ 0)) := by
  rw [← coulombField_gauss hφ hc]
  exact tendsto_finsetSum _ fun a _ ↦ sampledLink_limit hh hL a
    (along_continuous hφ (axes a)).neg (along_compact hc _).neg

end SeedCore.V5.B8Delta

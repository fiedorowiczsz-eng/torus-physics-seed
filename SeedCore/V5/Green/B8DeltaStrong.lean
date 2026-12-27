import SeedCore.V5.Green.B8DeltaInterpolation

/-!
Strong convergence on compact subsets, including those meeting the pole.
The integrability threshold p < 3 is the spatial dimension of the kernel.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ}
  {p : ℝ} {S : Set R3}

theorem integrableOn_inverse_power (hS : IsCompact S) (hp : p < 3) {C : ℝ} (hc : 0 ≤ C) :
    IntegrableOn (fun x : R3 ↦ C * ‖x‖ ^ (-p)) S volume := by
  apply LocallyIntegrable.integrableOn_isCompact _ hS
  refine locallyIntegrable_of_norm_le_rpow (C := C) (α := p) (by simp [R3])
    (by simpa [R3] using hp) ?_ ?_
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · exact (show Measurable (fun x : R3 ↦ C * ‖x‖ ^ (-p)) by fun_prop).aestronglyMeasurable

theorem cellPotential_power_limit_countable [l.IsCountablyGenerated]
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hS : IsCompact S) (hp : 0 < p) (hp' : p < 3) :
    (∀ᶠ j in l, IntegrableOn (fun x ↦ ‖cellPotential (k j) (h j) x - green x‖ ^ p) S volume) ∧
    Tendsto (fun j ↦ ∫ x in S, ‖cellPotential (k j) (h j) x - green x‖ ^ p) l (𝓝 0) := by
  let C := greenConstant + 1 / (4 * π)
  have hC : 0 < C := add_pos greenConstant_pos (by positivity)
  let F := fun j x ↦ ‖cellPotential (k j) (h j) x - green x‖ ^ p
  let g := fun x : R3 ↦ C ^ p * ‖x‖ ^ (-p)
  have hi : Integrable g (volume.restrict S) :=
    integrableOn_inverse_power hS hp' (Real.rpow_nonneg hC.le p)
  have hmeas (j : α) : AEStronglyMeasurable (F j) (volume.restrict S) := by
    have hc := measurable_cellPotential (k j) (h j)
    have hg : Measurable green := by unfold green; fun_prop
    exact (show Measurable (F j) by unfold F; fun_prop).aestronglyMeasurable
  have hb : ∀ᶠ j in l, ∀ᵐ x ∂volume.restrict S, ‖F j x‖ ≤ g x := by
    filter_upwards [hh.eventually self_mem_nhdsWithin] with j hj
    filter_upwards [(volume.restrict S).ae_ne (0 : R3)] with x hx
    unfold F g
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      Real.rpow_neg (norm_nonneg x), ← div_eq_mul_inv,
      ← Real.div_rpow hC.le (norm_nonneg x) p]
    exact Real.rpow_le_rpow (norm_nonneg _) (cellPotential_error_bound (k j) hj hx) hp.le
  have hlim : ∀ᵐ x ∂volume.restrict S, Tendsto (fun j ↦ F j x) l (𝓝 ((fun _ : R3 ↦ (0 : ℝ)) x)) := by
    filter_upwards [(volume.restrict S).ae_ne (0 : R3)] with x hx
    have he := ((cellPotential_tendsto hh hL hx).sub (tendsto_const_nhds (x := green x))).norm
    rw [sub_self, norm_zero] at he
    exact he.rpow_const_nhds_zero hp
  refine ⟨hb.mono fun j hj ↦ hi.mono' (hmeas j) hj, ?_⟩
  have he := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun _ ↦ (0 : ℝ)) g (Eventually.of_forall hmeas) hb hi hlim
  rw [integral_zero] at he
  exact he

def expandingMeshes : Filter (ℕ × ℝ) :=
  comap Prod.snd (𝓝[>] 0) ⊓ comap (fun q ↦ (q.1 : ℝ) * q.2) atTop

theorem expandingMeshes_countable : expandingMeshes.IsCountablyGenerated := by
  unfold expandingMeshes
  infer_instance

theorem expandingMeshes_mesh : Tendsto Prod.snd expandingMeshes (𝓝[>] (0 : ℝ)) :=
  tendsto_comap.mono_left inf_le_left

theorem expandingMeshes_volume :
    Tendsto (fun q : ℕ × ℝ ↦ (q.1 : ℝ) * q.2) expandingMeshes atTop :=
  tendsto_comap.mono_left inf_le_right

theorem tendsto_expandingMeshes (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ (k j, h j)) l expandingMeshes := by
  unfold expandingMeshes
  refine tendsto_inf.mpr ⟨?_, ?_⟩
  · rw [tendsto_comap_iff]
    exact hh
  · rw [tendsto_comap_iff]
    exact hL

theorem expandingMeshes_transfer (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    {P : ℕ → ℝ → Prop} {F : ℕ → ℝ → ℝ}
    (ht : (∀ᶠ q in expandingMeshes, P q.1 q.2) ∧
      Tendsto (fun q ↦ F q.1 q.2) expandingMeshes (𝓝 0)) :
    (∀ᶠ j in l, P (k j) (h j)) ∧ Tendsto (fun j ↦ F (k j) (h j)) l (𝓝 0) := by
  have hu := tendsto_expandingMeshes hh hL
  exact ⟨hu.eventually ht.1, ht.2.comp hu⟩

/-- No prescribed refinement rate. The countable base used for dominated
convergence belongs to the two physical parameters, not to the input index. -/
theorem cellPotential_power_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hS : IsCompact S) (hp : 0 < p) (hp' : p < 3) :
    (∀ᶠ j in l, IntegrableOn (fun x ↦ ‖cellPotential (k j) (h j) x - green x‖ ^ p) S volume) ∧
    Tendsto (fun j ↦ ∫ x in S, ‖cellPotential (k j) (h j) x - green x‖ ^ p) l (𝓝 0) := by
  have : expandingMeshes.IsCountablyGenerated := expandingMeshes_countable
  refine expandingMeshes_transfer hh hL
    (P := fun n d ↦ IntegrableOn (fun x ↦ ‖cellPotential n d x - green x‖ ^ p) S volume)
    (F := fun n d ↦ ∫ x in S, ‖cellPotential n d x - green x‖ ^ p) ?_
  exact cellPotential_power_limit_countable (k := Prod.fst)
    expandingMeshes_mesh expandingMeshes_volume hS hp hp'

/-- Strong local L² convergence in physical coordinates. -/
theorem cellPotential_L2 (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (hS : IsCompact S) :
    (∀ᶠ j in l, IntegrableOn (fun x ↦ ‖cellPotential (k j) (h j) x - green x‖ ^ 2) S volume) ∧
    Tendsto (fun j ↦ ∫ x in S, ‖cellPotential (k j) (h j) x - green x‖ ^ 2) l (𝓝 0) := by
  have he := cellPotential_power_limit hh hL hS (p := ((2 : ℕ) : ℝ)) (by norm_num) (by norm_num)
  simpa only [Real.rpow_natCast] using he

end SeedCore.V5.B8Delta

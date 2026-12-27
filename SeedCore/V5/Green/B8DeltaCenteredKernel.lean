import SeedCore.V5.Green.B8DeltaCenteredCube

/-!
Centered interpolation on the very same half-open period as the original
kernel. Every wrapped SEED node retains its value, including grid points
that represent more than one face of the closed cube.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h L : ℝ} {x : R3}

def centeredGridKernel (L : ℝ) (k : ℕ) :=
  (periodCell L).indicator
    (fun x ↦ ∑ t, placedKernel 0 k (periodMesh L k) (x + cornerJump L t))

theorem placedKernel_outside {d : Fin 2} (hx : x ∉ placedDomain d k h) :
    placedKernel d k h x = 0 := by
  unfold placedKernel cellPotential cellField
  exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ hx ⟨i, hi⟩) _

theorem memLp_centeredGridKernel (L : ℝ) (k : ℕ) (p : ℝ≥0∞) :
    MemLp (centeredGridKernel L k) p (volume.restrict (periodCell L)) := by
  suffices he : MemLp (centeredGridKernel L k) p volume from he.restrict _
  rw [centeredGridKernel, memLp_indicator_iff_restrict (measurableSet_periodCell L).nullMeasurableSet]
  have hi : MemLp (cellPotential k (periodMesh L k)) p volume := memLp_cellField _ _ _
  have hm : MemLp (placedKernel 0 k (periodMesh L k)) p volume :=
    hi.comp_measurePreserving (measurePreserving_add_right volume (periodMesh L k • sampleShift 0))
  refine memLp_finsetSum _ fun t _ ↦ ?_
  exact (hm.comp_measurePreserving (measurePreserving_add_right volume (cornerJump L t))).restrict _

theorem centeredGridKernel_at (hL : 0 < L) (hx : x ∈ periodCell L)
    {t : CornerBits} (ht : x + cornerJump L t ∈ placedDomain 0 k (periodMesh L k)) :
    centeredGridKernel L k x = placedKernel 0 k (periodMesh L k) (x + cornerJump L t) := by
  have he := exists_unique_centered_jump (k := k) (periodMesh_pos hL k) (periodMesh_width L k) hx
  rw [centeredGridKernel, indicator_of_mem hx, Finset.sum_eq_single t]
  · intro u _ hn
    exact placedKernel_outside fun hu ↦ hn (he.unique hu ht)
  · simp

theorem centeredGridKernel_wrap (hL : 0 < L) (hx : x ∈ placedDomain 0 k (periodMesh L k)) :
    centeredGridKernel L k (wrap L x) = placedKernel 0 k (periodMesh L k) x := by
  obtain ⟨t, ht, _⟩ := exists_unique_period_jump (periodMesh_pos hL k) (periodMesh_width L k) hx
  have he : wrap L x + cornerJump L t = x := by rw [wrap_corner_jump hL ht, sub_add_cancel]
  rw [centeredGridKernel_at hL (wrap_mem hL x) (t := t) (by rwa [he]), he]

theorem centeredGridKernel_node (hL : 0 < L) (i : Cube k) :
    centeredGridKernel L k (wrap L (grid (periodMesh L k) i)) = scaledGreen (periodMesh L k) i := by
  have hh := periodMesh_pos hL k
  have hi : grid (periodMesh L k) i + periodMesh L k • sampleShift 0 ∈ cell (periodMesh L k) i := by
    refine mem_cell.mpr fun a ↦ ?_
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sampleShift_apply,
      show parityShift 0 = 1 / 2 by norm_num [parityShift]]
    constructor <;> linarith
  rw [centeredGridKernel_wrap hL ⟨i, hi⟩, placedKernel, cellPotential, cellField_eq hh _ hi]

theorem centeredGridKernel_odd_width (hL : 0 < L) (n : ℕ) :
    centeredGridKernel L (2 * n) = torusGridKernel L (2 * n) := by
  let k := parityIndex 0 n
  have hh := periodMesh_pos hL k
  have hw : width k * periodMesh L k = L := periodMesh_width L k
  have hd := placedDomain_parity hh 0 n
  have hf := placedKernel_parity 0 n (periodMesh L k)
  rw [show width (parityIndex 0 n) * periodMesh L k = L from hw] at hd hf
  change centeredGridKernel L k = torusGridKernel L k
  funext y
  by_cases hy : y ∈ periodCell L
  · have hz : y + cornerJump L (fun _ ↦ false) = y := by
      ext a
      simp [cornerJump]
    rw [centeredGridKernel_at hL hy (t := fun _ ↦ false) (by rw [hz]; exact hd.symm ▸ hy), hz]
    exact congrFun hf y
  · rw [centeredGridKernel, indicator_of_notMem hy, torusGridKernel_outside hL k hy]

end SeedCore.V5.B8Delta

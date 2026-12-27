import SeedCore.V5.Green.B8DeltaSmoothL2
import SeedCore.V5.Green.B8DeltaGridEnergy

/-!
Physical sampling boxes for both parities. The lower corner of the
first box is the lower corner of the chosen volume cell. All statements
use actual restricted Lebesgue measure.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set Function
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {x y : R3}

def periodTile (L : ℝ) (i : Cube k) : Set R3 :=
  {x | x - periodOffset k (periodMesh L k) L ∈ cell (periodMesh L k) i}

theorem measurableSet_periodTile (L : ℝ) (i : Cube k) : MeasurableSet (periodTile L i) :=
  (measurableSet_cell _ i).preimage (measurable_id.sub_const _)

theorem periodTile_subset (hL : 0 < L) (i : Cube k) : periodTile L i ⊆ periodCell L := by
  intro x hx
  have he := (translated_cell_period (periodMesh_pos hL k) (periodMesh_width L k)
    (x := x - periodOffset k (periodMesh L k) L)).mpr ⟨i, hx⟩
  rwa [sub_add_cancel] at he

theorem periodTile_union (hL : 0 < L) (k : ℕ) :
    (⋃ i : Cube k, periodTile L i) = periodCell L := by
  ext x
  rw [mem_iUnion]
  have he := translated_cell_period (periodMesh_pos hL k) (periodMesh_width L k)
    (x := x - periodOffset k (periodMesh L k) L)
  rw [sub_add_cancel] at he
  exact he.symm

theorem periodTile_disjoint (hL : 0 < L) (k : ℕ) :
    Pairwise (Disjoint on (periodTile L : Cube k → Set R3)) := by
  intro i j hij
  exact disjoint_left.mpr fun _ hi hj ↦ hij (cell_unique (periodMesh_pos hL k) hi hj)

theorem integral_periodTile_sum (hL : 0 < L) (k : ℕ) {f : R3 → ℝ}
    (hi : IntegrableOn f (periodCell L) volume) :
    (∫ x in periodCell L, f x) = ∑ i : Cube k, ∫ x in periodTile L i, f x := by
  rw [← periodTile_union hL k]
  exact integral_iUnion_fintype (measurableSet_periodTile L) (periodTile_disjoint hL k)
    fun i ↦ hi.mono_set (periodTile_subset hL i)

theorem periodTile_shift (L : ℝ) (i : Cube k) (u : R3) :
    grid (periodMesh L k) i + u ∈ periodTile L i ↔ u ∈ periodTile L (center k) := by
  simp only [periodTile, mem_ofPred_eq, add_sub_assoc, cell_shift]

theorem integral_periodTile_shift (L : ℝ) (i : Cube k) (f : R3 → ℝ) :
    (∫ x in periodTile L i, f x) =
      ∫ y in periodTile L (center k), f (grid (periodMesh L k) i + y) := by
  rw [← integral_indicator (measurableSet_periodTile L i),
    ← integral_add_left_eq_self ((periodTile L i).indicator f) (grid (periodMesh L k) i),
    ← integral_indicator (measurableSet_periodTile L (center k))]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ periodTile L (center k)
  · rw [indicator_of_mem hy, indicator_of_mem ((periodTile_shift L i y).mpr hy)]
  · rw [indicator_of_notMem hy, indicator_of_notMem (mt (periodTile_shift L i y).mp hy)]

theorem volume_periodTile (L : ℝ) (i : Cube k) :
    volume (periodTile L i) = ENNReal.ofReal (periodMesh L k) ^ 3 := by
  rw [← volume_cell (periodMesh L k) i]
  exact (measurePreserving_sub_right volume (periodOffset k (periodMesh L k) L)).measure_preimage
    (measurableSet_cell _ i).nullMeasurableSet

theorem volumeReal_periodTile (hL : 0 < L) (i : Cube k) :
    volume.real (periodTile L i) = periodMesh L k ^ 3 := by
  rw [measureReal_def, volume_periodTile, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (periodMesh_pos hL k).le]

theorem periodTile_coords {i : Cube k} (hx : x ∈ periodTile L i) (hy : y ∈ periodTile L i)
    (a : Fin 3) : |x a - y a| ≤ periodMesh L k := by
  have h₁ := mem_cell.mp hx a
  have h₂ := mem_cell.mp hy a
  rw [PiLp.sub_apply] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem periodField_tile (hL : 0 < L) {i : Cube k} (hx : x ∈ periodTile L i)
    (u : Cube k → ℝ) : periodField L k u x = u i :=
  cellField_eq (periodMesh_pos hL k) u hx

end SeedCore.V5.B8Delta

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equal-volume cells for the cubic Fourier grid

Coordinates are in cycles per lattice spacing. The point with index j is
(j - ⌊N/2⌋)/N. It lies at the left endpoint for even N and at the midpoint for
odd N. In particular both parities sample the zero mode exactly.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

/-- Frequency space with the maximum norm and product Lebesgue measure. -/
abbrev Freq := Fin 3 → ℝ

/-- A fixed displacement on the infinite lattice. -/
abbrev Site := Fin 3 → ℤ

/-- A complete set of Fourier indices for a cube of side N. -/
abbrev Grid (N : ℕ) := Fin 3 → Fin N

/-- One fundamental domain of the reciprocal lattice. -/
def zone : Set Freq := Set.univ.pi fun _ => Ico (-(1 : ℝ) / 2) (1 / 2)

/-- The half-open cube labeled by k. -/
def cell {N : ℕ} (k : Grid N) : Set Freq :=
  Set.univ.pi fun i => Ico ((k i).val / (N : ℝ) - 1 / 2)
    (((k i).val + 1 : ℝ) / N - 1 / 2)

/-- Grid node in the centered Brillouin zone. -/
def node {N : ℕ} (k : Grid N) : Freq :=
  fun i => ((k i).val - (↑(N / 2) : ℝ)) / N

variable {N : ℕ} {ξ : Freq}

theorem side_pos (k : Grid N) : 0 < N := Nat.zero_lt_of_lt (k 0).isLt

theorem mem_zone : ξ ∈ zone ↔ ∀ i, -1 / 2 ≤ ξ i ∧ ξ i < 1 / 2 :=
  Set.mem_univ_pi

theorem zone_measurable : MeasurableSet zone :=
  (measurableSet_pi (Set.countable_univ (α := Fin 3))).2 (.inl fun _ _ => measurableSet_Ico)

theorem cell_measurable (k : Grid N) : MeasurableSet (cell k) :=
  (measurableSet_pi (Set.countable_univ (α := Fin 3))).2 (.inl fun _ _ => measurableSet_Ico)

theorem mem_cell (k : Grid N) : ξ ∈ cell k ↔
    ∀ i, (k i).val / (N : ℝ) - 1 / 2 ≤ ξ i ∧ ξ i < ((k i).val + 1 : ℝ) / N - 1 / 2 :=
  Set.mem_univ_pi

theorem mem_cell_scaled (k : Grid N) : ξ ∈ cell k ↔ ∀ i,
    ((k i).val : ℝ) ≤ (ξ i + 1 / 2) * N ∧ (ξ i + 1 / 2) * N < (k i).val + 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast side_pos k
  simp only [mem_cell, sub_le_iff_le_add, lt_sub_iff_add_lt, div_le_iff₀ hn, lt_div_iff₀ hn]

theorem cell_subset_zone (k : Grid N) : cell k ⊆ zone := by
  intro ξ h
  have hn : (0 : ℝ) < N := by exact_mod_cast side_pos k
  refine mem_zone.mpr fun i => ?_
  obtain ⟨hl, hu⟩ := (mem_cell k).mp h i
  have hl' : 0 ≤ (k i).val / (N : ℝ) := by positivity
  have hu' : ((k i).val + 1 : ℝ) / N ≤ 1 := by
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast (k i).isLt
  constructor <;> linarith

theorem exists_cell (hn : 0 < N) (h : ξ ∈ zone) : ∃ k : Grid N, ξ ∈ cell k := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  let t (i : Fin 3) : ℝ := (ξ i + 1 / 2) * N
  have ht (i : Fin 3) : 0 ≤ t i :=
    mul_nonneg (by linarith [(mem_zone.mp h i).1]) hn'.le
  have hi (i : Fin 3) : ⌊t i⌋₊ < N := by
    apply (Nat.floor_lt (ht i)).mpr
    exact mul_lt_of_lt_one_left hn' (by linarith [(mem_zone.mp h i).2])
  refine ⟨fun i => ⟨⌊t i⌋₊, hi i⟩, (mem_cell_scaled _).mpr fun i => ?_⟩
  exact ⟨Nat.floor_le (ht i), Nat.lt_floor_add_one (t i)⟩

theorem cell_unique {k l : Grid N} (hk : ξ ∈ cell k) (hl : ξ ∈ cell l) : k = l := by
  funext i
  apply Fin.ext
  obtain ⟨hak, hbk⟩ := (mem_cell_scaled k).mp hk i
  obtain ⟨hal, hbl⟩ := (mem_cell_scaled l).mp hl i
  have h₁ : (k i).val < (l i).val + 1 := by exact_mod_cast hak.trans_lt hbl
  have h₂ : (l i).val < (k i).val + 1 := by exact_mod_cast hal.trans_lt hbk
  omega

theorem node_mem_cell (k : Grid N) : node k ∈ cell k := by
  have hn : (0 : ℝ) < N := by exact_mod_cast side_pos k
  have hlo : (↑(N / 2) : ℝ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
  have hhi : (N : ℝ) < (↑(N / 2) + 1 : ℝ) * 2 := by
    exact_mod_cast (show N < (N / 2 + 1) * 2 by omega)
  refine (mem_cell_scaled _).mpr fun i => ?_
  rw [node, add_mul, div_mul_cancel₀ _ hn.ne']
  constructor <;> linarith

theorem node_mem_zone (k : Grid N) : node k ∈ zone := cell_subset_zone k (node_mem_cell k)

theorem cell_dist_le {k : Grid N} (h : ξ ∈ cell k) : dist (node k) ξ ≤ 1 / N := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))).mpr fun i => ?_
  obtain ⟨ha, hb⟩ := (mem_cell k).mp h i
  obtain ⟨hc, hd⟩ := (mem_cell k).mp (node_mem_cell k) i
  rw [add_div] at hb hd
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- A nonzero grid mode has maximum norm at least one grid spacing. -/
theorem mesh_le_node {k : Grid N} (h : node k ≠ 0) : 1 / (N : ℝ) ≤ ‖node k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, (k i).val ≠ N / 2 := by
    by_contra! hzero
    apply h
    funext j
    simp [node, hzero j]
  refine le_trans ?_ (norm_le_pi_norm (node k) i)
  rw [Real.norm_eq_abs, node, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hh : ((k i).val : ℝ) + 1 ≤ ↑(N / 2) := by exact_mod_cast hlt
    linarith [neg_le_abs (((k i).val : ℝ) - ↑(N / 2))]
  · have hh : (↑(N / 2) : ℝ) + 1 ≤ (k i).val := by exact_mod_cast hgt
    linarith [le_abs_self (((k i).val : ℝ) - ↑(N / 2))]

theorem norm_le_twice_node {k : Grid N} (h : ξ ∈ cell k) (hk : node k ≠ 0) :
    ‖ξ‖ ≤ 2 * ‖node k‖ := by
  have hd := (cell_dist_le h).trans (mesh_le_node hk)
  rw [dist_comm, dist_eq_norm] at hd
  exact (norm_le_norm_sub_add ξ (node k)).trans (by linarith)

theorem cell_volume (k : Grid N) : volume.real (cell k) = (1 / (N : ℝ)) ^ 3 := by
  have hw (i : Fin 3) : ((k i).val + 1 : ℝ) / N - 1 / 2 -
      ((k i).val / (N : ℝ) - 1 / 2) = 1 / N := by ring
  rw [measureReal_def, cell, Real.volume_pi_Ico_toReal]
  · simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i
    exact sub_nonneg.mp ((hw i).symm ▸ (by positivity : (0 : ℝ) ≤ 1 / N))

theorem zone_volume : volume zone = 1 := by
  rw [zone, Real.volume_pi_Ico]
  norm_num

theorem cell_volume_finite (k : Grid N) : volume (cell k) ≠ ⊤ :=
  ne_of_lt ((measure_mono (cell_subset_zone k)).trans_lt (by rw [zone_volume]; simp))

end SeedCore.V5.B8Riemann

end

import SeedCore.V5.Green.B8DeltaElectricCells

/-!
Physical quadrature of the electric field against a test sampled at
the actual link midpoint. The volume integral of the cell function is
the atomic pairing with weights h³ times the corresponding SEED links.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Real

namespace SeedCore.V5.B8Delta

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {h R B : ℝ} {a : Fin 3} {x : R3} {φ : R3 → F}

def sampledLink (k : ℕ) (h : ℝ) (a : Fin 3) (φ : R3 → F) :=
  ∑ i : Cube k, (h ^ 3 * electricLink h (center k) i a) • φ (edgeMid h (center k) i a)

def linkCell (k : ℕ) (h : ℝ) (a : Fin 3) (φ : R3 → F) (x : R3) :=
  ∑ i : Cube k, (cell h i).indicator
    (fun _ ↦ electricLink h (center k) i a • φ (edgeMid h (center k) i a)) x

theorem linkCell_eq (hh : 0 < h) {i : Cube k} (hi : x ∈ cell h i) (a : Fin 3) (φ : R3 → F) :
    linkCell k h a φ x = electricLink h (center k) i a • φ (edgeMid h (center k) i a) := by
  rw [linkCell, Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · intro j _ hj
    exact indicator_of_notMem (fun hj' ↦ hj (cell_unique hh hj' hi)) _
  · simp

theorem integrable_linkCell (k : ℕ) (h : ℝ) (a : Fin 3) (φ : R3 → F) :
    Integrable (linkCell k h a φ) volume := by
  unfold linkCell
  refine integrable_finsetSum _ fun i _ ↦ ?_
  rw [integrable_indicator_iff (measurableSet_cell h i)]
  exact integrableOn_const (by rw [volume_cell]; finiteness)

theorem integral_linkCell [CompleteSpace F] (k : ℕ) (hh : 0 < h) (a : Fin 3) (φ : R3 → F) :
    (∫ x, linkCell k h a φ x) = sampledLink k h a φ := by
  unfold linkCell sampledLink
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_cell h i), measureReal_def, volume_cell,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le, smul_smul]
  · intro i _
    rw [integrable_indicator_iff (measurableSet_cell h i)]
    exact integrableOn_const (by rw [volume_cell]; finiteness)

theorem edgeMid_center (h : ℝ) (i : Cube k) (a : Fin 3) :
    edgeMid h (center k) i a = grid h i + (h / 2) • axes a := by
  rw [edgeMid, displacement, sub_self, zero_add]

theorem edgeMid_cell_distance (hh : 0 < h) {i : Cube k} (hi : x ∈ cell h i) (a : Fin 3) :
    ‖edgeMid h (center k) i a - x‖ ≤ 3 * h := by
  rw [edgeMid_center, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, axes.orthonormal.norm_eq_one, Real.norm_eq_abs, abs_of_pos (half_pos hh)]
  linarith [cell_distance hh hi]

def electricMajorant (R : ℝ) :=
  (ball (0 : R3) R).indicator (fun x ↦ 8 * π * electricBound * ‖coulombField x‖)

theorem integrable_electricMajorant (R : ℝ) : Integrable (electricMajorant R) volume := by
  rw [electricMajorant, integrable_indicator_iff measurableSet_ball]
  exact ((coulombField_locallyIntegrable.integrableOn_isCompact
    (isCompact_closedBall (0 : R3) R)).mono_set ball_subset_closedBall).norm.const_mul _

theorem integral_electricMajorant (hR : 0 < R) :
    (∫ x, electricMajorant R x) = 8 * π * electricBound * R := by
  rw [electricMajorant, integral_indicator measurableSet_ball, integral_const_mul,
    integral_coulombField_norm_ball hR]

theorem electricMajorant_nonneg (R : ℝ) (x : R3) : 0 ≤ electricMajorant R x := by
  have he := electricBound_pos
  exact indicator_nonneg (fun _ _ ↦ by positivity) _

theorem linkCell_bound (k : ℕ) (hh : 0 < h) (hs : h ≤ 1) (a : Fin 3)
    (hu : ∀ y, R ≤ ‖y‖ → φ y = 0) (hb : 0 ≤ B) (hB : ∀ y, ‖φ y‖ ≤ B) (hx : x ≠ 0) :
    ‖linkCell k h a φ x‖ ≤ electricMajorant (R + 3) x * B := by
  have hn := mul_nonneg (electricMajorant_nonneg (R + 3) x) hb
  by_cases he : ∃ i : Cube k, x ∈ cell h i
  · obtain ⟨i, hi⟩ := he
    rw [linkCell_eq hh hi]
    by_cases hz : R ≤ ‖edgeMid h (center k) i a‖
    · rw [hu _ hz, smul_zero, norm_zero]
      exact hn
    have hr : x ∈ ball (0 : R3) (R + 3) := by
      have ht := norm_sub_norm_le x (edgeMid h (center k) i a)
      rw [norm_sub_rev] at ht
      exact mem_ball_zero_iff.mpr (by linarith [edgeMid_cell_distance hh hi a])
    rw [norm_smul]
    refine mul_le_mul ?_ (hB _) (norm_nonneg _) (electricMajorant_nonneg _ _)
    have ht := cellElectric_bound k hh hx
    rw [cellElectric_eq hh hi] at ht
    refine ((PiLp.norm_apply_le (electricVector h (center k) i) a).trans ht).trans_eq ?_
    rw [electricMajorant, indicator_of_mem hr, coulombField_norm]
    field_simp
    ring
  · have hz : linkCell k h a φ x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ he ⟨i, hi⟩) _
    rw [hz, norm_zero]
    exact hn

theorem sampledLink_bound [CompleteSpace F] (k : ℕ) (hh : 0 < h) (hs : h ≤ 1) (a : Fin 3)
    (hR : 0 < R) (hu : ∀ y, R ≤ ‖y‖ → φ y = 0) (hb : 0 ≤ B) (hB : ∀ y, ‖φ y‖ ≤ B) :
    ‖sampledLink k h a φ‖ ≤ 8 * π * electricBound * (R + 3) * B := by
  rw [← integral_linkCell k hh, ← integral_electricMajorant (show 0 < R + 3 by positivity),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_electricMajorant _).mul_const _) ?_
  filter_upwards [volume.ae_ne (0 : R3)] with y hy
  exact linkCell_bound k hh hs a hu hb hB hy

end SeedCore.V5.B8Delta

import SeedCore.V5.Green.B8DeltaErrorCoefficient
import SeedCore.V5.Green.B8DeltaInfiniteVolume

/-!
Two consistent placements for the interpolation, independently of
parity. The corresponding fundamental cube moves by at most one mesh
width in each coordinate. The values at the SEED nodes are unchanged.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {d : Fin 2} {h : ℝ} {x : R3}

def sampleShift (d : Fin 2) : R3 := WithLp.toLp 2 fun _ ↦ parityShift d

def placedDomain (d : Fin 2) (k : ℕ) (h : ℝ) : Set R3 :=
  {y | ∃ i : Cube k, y + h • sampleShift d ∈ cell h i}

def placedKernel (d : Fin 2) (k : ℕ) (h : ℝ) (x : R3) :=
  cellPotential k h (x + h • sampleShift d)

def placedError (d : Fin 2) (k : ℕ) (h : ℝ) :=
  (placedDomain d k h).indicator (placedKernel d k h - physicalKernel (width k * h))

def placedDistance (d : Fin 2) (k : ℕ) (h : ℝ) :=
  √(∫ x, ‖placedError d k h x‖ ^ 2)

theorem sampleShift_apply (d : Fin 2) (a : Fin 3) : sampleShift d a = parityShift d := rfl

theorem sampleShift_bounds (d : Fin 2) (a : Fin 3) :
    0 ≤ sampleShift d a ∧ sampleShift d a ≤ 1 := by
  fin_cases d <;> norm_num [sampleShift_apply, parityShift]

theorem measurableSet_placedDomain (d : Fin 2) (k : ℕ) (h : ℝ) :
    MeasurableSet (placedDomain d k h) := by
  rw [placedDomain, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦
    (measurableSet_cell h i).preimage (measurable_id.add_const _)

theorem mem_placedDomain (hh : 0 < h) :
    x ∈ placedDomain d k h ↔
      x + h • sampleShift d + periodOffset k h (width k * h) ∈ periodCell (width k * h) :=
  (translated_cell_period hh rfl).symm

theorem placedDomain_unit (hx : x ∈ placedDomain d k 1) :
    x + sampleShift d + periodOffset k 1 (width k) ∈ periodCell (width k) := by
  simpa only [one_smul, mul_one] using (mem_placedDomain one_pos).mp hx

theorem placedDomain_inner (d : Fin 2) (hk : 8 ≤ width k) (hx : ‖x‖ < width k / 4) :
    x ∈ placedDomain d k 1 := by
  rw [mem_placedDomain one_pos, one_smul, mul_one]
  refine mem_periodCell_of_abs_lt fun a ↦ ?_
  have h₁ := sampleShift_bounds d a
  have h₂ : -1 ≤ periodOffset k 1 (width k) a ∧ periodOffset k 1 (width k) a ≤ 0 :=
    period_offset_bounds one_pos (mul_one _) a
  have h₃ := PiLp.norm_apply_le x a
  rw [Real.norm_eq_abs, abs_le] at h₃
  rw [PiLp.add_apply, PiLp.add_apply, abs_lt]
  constructor <;> linarith

theorem placedDomain_coordinate (hx : x ∈ placedDomain d k 1) (a : Fin 3) :
    |x a| ≤ width k / 2 + 1 := by
  have h₁ := sampleShift_bounds d a
  have h₂ : -1 ≤ periodOffset k 1 (width k) a ∧ periodOffset k 1 (width k) a ≤ 0 :=
    period_offset_bounds one_pos (mul_one _) a
  have hu := mem_periodCell.mp (placedDomain_unit hx) a
  rw [PiLp.add_apply, PiLp.add_apply] at hu
  rw [abs_le]
  constructor <;> linarith

theorem placedDomain_outer (hk : 8 ≤ width k) (hx : x ∈ placedDomain d k 1) :
    ‖x‖ ≤ 2 * width k := by
  obtain ⟨a, ha⟩ := exists_large_coord x
  linarith [placedDomain_coordinate hx a]

theorem placedDomain_model (hk : 8 ≤ width k) (hx : x ∈ placedDomain d k 1) :
    physicalKernel (width k) x = green x + smoothVolume (width k) x :=
  physicalKernel_formula (width_pos k) (fun a ↦ by linarith [placedDomain_coordinate hx a])

theorem placedDomain_node (hx : x ∈ placedDomain d k 1) :
    ∃ i : Cube k, placedKernel d k 1 x = pointGreen k i ∧
      paritySite d x = integerOffset i ∧ ‖grid 1 i - x‖ ≤ 2 := by
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [placedKernel, cellPotential, cellField_eq one_pos _ hi, scaledGreen, div_one]
  · funext a
    have hu := mem_cell.mp hi a
    rw [one_smul, PiLp.add_apply, sampleShift_apply] at hu
    rw [paritySite, Int.floor_eq_iff, ← integerPoint_apply, integerPoint_offset]
    exact hu
  · obtain ⟨a, ha⟩ := exists_large_coord (grid 1 i - x)
    have hu := mem_cell.mp hi a
    rw [one_smul, PiLp.add_apply] at hu
    rw [PiLp.sub_apply] at ha
    refine ha.trans ?_
    have hb : |grid 1 i a - x a| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [sampleShift_bounds d a]
    linarith

end SeedCore.V5.B8Delta

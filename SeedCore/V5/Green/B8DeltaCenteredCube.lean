import SeedCore.V5.Green.B8DeltaPlacedRate

/-!
Moving centered cells back to the original half-open cube only requires
one forward period per axis. The uniqueness assertions are pointwise,
including every lower face and every seam.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h L : ℝ} {x : R3}

abbrev CornerBits := Fin 3 → Bool

def cornerJump (L : ℝ) (t : CornerBits) : R3 :=
  WithLp.toLp 2 fun a ↦ if t a then L else 0

def centerLower (k : ℕ) (h : ℝ) := -((↑(k / 2) : ℝ) * h) - h / 2

theorem centerLower_bounds (hh : 0 < h) (hw : width k * h = L) :
    -(L / 2) ≤ centerLower k h ∧ centerLower k h ≤ L / 2 := by
  have hp := mul_pos (width_pos k) hh
  unfold centerLower
  rw [← hw]
  unfold width at hp ⊢
  constructor <;> linarith [grid_end_le k hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) (k / 2)) hh.le]

theorem mem_centeredDomain (hh : 0 < h) (hw : width k * h = L) :
    x ∈ placedDomain 0 k h ↔
      ∀ a, centerLower k h ≤ x a ∧ x a < centerLower k h + L := by
  rw [mem_placedDomain hh, hw, mem_periodCell]
  refine forall_congr' fun a ↦ ?_
  rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sampleShift_apply,
    show parityShift 0 = 1 / 2 by norm_num [parityShift]]
  change -(L / 2) ≤ x a + h * (1 / 2) + ((↑(k / 2) : ℝ) * h - L / 2) ∧
    x a + h * (1 / 2) + ((↑(k / 2) : ℝ) * h - L / 2) < L / 2 ↔ _
  unfold centerLower
  constructor <;> intro ha <;> constructor <;> linarith

theorem exists_unique_centered_jump (hh : 0 < h) (hw : width k * h = L)
    (hx : x ∈ periodCell L) :
    ∃! t : CornerBits, x + cornerJump L t ∈ placedDomain 0 k h := by
  let t : CornerBits := fun a ↦ decide (x a < centerLower k h)
  have ht : x + cornerJump L t ∈ placedDomain 0 k h := by
    refine (mem_centeredDomain hh hw).mpr fun a ↦ ?_
    have ha := mem_periodCell.mp hx a
    have hu := centerLower_bounds hh hw
    rw [PiLp.add_apply]
    change centerLower k h ≤ x a + (if t a then L else 0) ∧
      x a + (if t a then L else 0) < centerLower k h + L
    simp only [t, decide_eq_true_eq]
    split <;> constructor <;> linarith
  refine ⟨t, ht, ?_⟩
  intro u hu
  funext a
  have h₁ := (mem_centeredDomain hh hw).mp hu a
  have h₂ := (mem_centeredDomain hh hw).mp ht a
  simp only [PiLp.add_apply, cornerJump] at h₁ h₂
  cases h₃ : u a <;> cases h₄ : t a <;> simp [h₃, h₄] at h₁ h₂ ⊢ <;> linarith

theorem exists_unique_period_jump (hh : 0 < h) (hw : width k * h = L)
    (hx : x ∈ placedDomain 0 k h) :
    ∃! t : CornerBits, x - cornerJump L t ∈ periodCell L := by
  let t : CornerBits := fun a ↦ decide (L / 2 ≤ x a)
  have ht : x - cornerJump L t ∈ periodCell L := by
    refine mem_periodCell.mpr fun a ↦ ?_
    have ha := (mem_centeredDomain hh hw).mp hx a
    have hu := centerLower_bounds hh hw
    rw [PiLp.sub_apply]
    change -(L / 2) ≤ x a - (if t a then L else 0) ∧ x a - (if t a then L else 0) < L / 2
    simp only [t, decide_eq_true_eq]
    split <;> constructor <;> linarith
  refine ⟨t, ht, ?_⟩
  intro u hu
  funext a
  have h₁ := mem_periodCell.mp hu a
  have h₂ := mem_periodCell.mp ht a
  simp only [PiLp.sub_apply, cornerJump] at h₁ h₂
  cases h₃ : u a <;> cases h₄ : t a <;> simp [h₃, h₄] at h₁ h₂ ⊢ <;> linarith

theorem wrap_corner_jump (hL : 0 < L) {t : CornerBits} (hx : x - cornerJump L t ∈ periodCell L) :
    wrap L x = x - cornerJump L t := by
  ext a
  have ha := mem_periodCell.mp hx a
  rw [wrap_apply, PiLp.sub_apply]
  rw [PiLp.sub_apply] at ha
  change _ - _ = x a - (if t a then L else 0)
  change -(L / 2) ≤ x a - (if t a then L else 0) ∧ x a - (if t a then L else 0) < L / 2 at ha
  cases he : t a
  · simp [he] at ha
    have hf : ⌊(x a + L / 2) / L⌋ = 0 := by
      rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
      norm_num
      constructor <;> linarith
    simp [hf]
  · simp [he] at ha
    have hf : ⌊(x a + L / 2) / L⌋ = 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
      norm_num
      constructor <;> linarith
    simp [hf]

end SeedCore.V5.B8Delta

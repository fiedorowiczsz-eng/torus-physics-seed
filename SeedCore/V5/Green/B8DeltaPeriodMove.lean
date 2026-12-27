import SeedCore.V5.Green.B8DeltaCenteredCube
import Mathlib.MeasureTheory.Function.Floor

/-!
Wrapped translations act on the original half-open cube. An arbitrary
translation can be chosen in the positive cube, so each orbit crosses
at most one face in each direction during this move.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {x v : R3}

def periodMove (L : ℝ) (v x : R3) := wrap L (x + v)

theorem wrap_measurable (L : ℝ) : Measurable (wrap L) := by
  refine measurable_id.sub ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp ?_)
  refine Measurable.of_eval fun a ↦ ?_
  have h : Measurable (fun x : R3 ↦ (x a + L / 2) / L) := by fun_prop
  exact (measurable_of_countable (f := fun z : ℤ ↦ (z : ℝ) * L)).comp h.floor

theorem periodMove_measurable (L : ℝ) : Measurable (fun p : R3 × R3 ↦ periodMove L p.1 p.2) :=
  (wrap_measurable L).comp (measurable_snd.add measurable_fst)

theorem wrap_on_periodCell (hL : 0 < L) (hx : x ∈ periodCell L) : wrap L x = x := by
  have he : cornerJump L (fun _ ↦ false) = 0 := by ext a; simp [cornerJump]
  exact (wrap_corner_jump hL (t := fun _ ↦ false) (x := x) (by rwa [he, sub_zero])).trans
    (by rw [he, sub_zero])

theorem periodMove_reduce (hL : 0 < L) (v : R3) :
    ∃ d : R3, (∀ a, 0 ≤ d a ∧ d a < L) ∧ periodMove L v = periodMove L d := by
  let e : R3 := WithLp.toLp 2 fun _ ↦ L / 2
  let d := v - periodShift L (v - e)
  refine ⟨d, ?_, ?_⟩
  · intro a
    have hu := mem_periodCell.mp (wrap_mem hL (v - e)) a
    rw [wrap, PiLp.sub_apply, PiLp.sub_apply, show e a = L / 2 from rfl] at hu
    unfold d
    rw [PiLp.sub_apply]
    constructor <;> linarith
  · funext y
    rw [periodMove, periodMove, show y + d = y + v - periodShift L (v - e) by unfold d; abel]
    exact (((cubePeriodic_wrap hL).shift_period (v - e)).sub_eq _).symm

def moveJump (L : ℝ) (v : R3) (t : CornerBits) := v - cornerJump L t

theorem periodMove_forward (hv : ∀ a, 0 ≤ v a ∧ v a < L) (hx : x ∈ periodCell L) :
    ∃! t : CornerBits, x + moveJump L v t ∈ periodCell L := by
  let t : CornerBits := fun a ↦ decide (L / 2 ≤ x a + v a)
  have ht : x + moveJump L v t ∈ periodCell L := by
    refine mem_periodCell.mpr fun a ↦ ?_
    have ha := mem_periodCell.mp hx a
    have hb := hv a
    simp only [moveJump, PiLp.add_apply, PiLp.sub_apply, cornerJump,
      t, decide_eq_true_eq]
    split <;> constructor <;> linarith
  refine ⟨t, ht, ?_⟩
  intro u hu
  funext a
  have h₁ := mem_periodCell.mp hu a
  have h₂ := mem_periodCell.mp ht a
  simp only [moveJump, PiLp.add_apply, PiLp.sub_apply, cornerJump] at h₁ h₂
  cases h₃ : u a <;> cases h₄ : t a <;> simp [h₃, h₄] at h₁ h₂ ⊢ <;> linarith

theorem periodMove_backward (hv : ∀ a, 0 ≤ v a ∧ v a < L) (hx : x ∈ periodCell L) :
    ∃! t : CornerBits, x - moveJump L v t ∈ periodCell L := by
  let t : CornerBits := fun a ↦ decide (x a - v a < -(L / 2))
  have ht : x - moveJump L v t ∈ periodCell L := by
    refine mem_periodCell.mpr fun a ↦ ?_
    have ha := mem_periodCell.mp hx a
    have hb := hv a
    simp only [moveJump, PiLp.sub_apply, cornerJump, t, decide_eq_true_eq]
    split <;> constructor <;> linarith
  refine ⟨t, ht, ?_⟩
  intro u hu
  funext a
  have h₁ := mem_periodCell.mp hu a
  have h₂ := mem_periodCell.mp ht a
  simp only [moveJump, PiLp.sub_apply, cornerJump] at h₁ h₂
  cases h₃ : u a <;> cases h₄ : t a <;> simp [h₃, h₄] at h₁ h₂ ⊢ <;> linarith

theorem periodMove_jump (hL : 0 < L) {t : CornerBits} (hx : x + moveJump L v t ∈ periodCell L) :
    periodMove L v x = x + moveJump L v t := by
  rw [moveJump, ← add_sub_assoc] at hx ⊢
  exact wrap_corner_jump hL hx

end SeedCore.V5.B8Delta

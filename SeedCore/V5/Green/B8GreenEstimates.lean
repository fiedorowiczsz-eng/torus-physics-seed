import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # B8.1. Jawna reszta szóstego rzędu symbolu różnicowego -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

private theorem cos_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (t : ℝ) := 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hd (t : ℝ) : deriv f t = Real.sin t - (t - t ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have h : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hd]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset ht))
  have hz : f 0 = 0 := by simp [f]
  exact sub_nonneg.mp (hz.symm.trans_le (h (Set.mem_Ici.mpr le_rfl) hx hx))

private theorem sin_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (t : ℝ) := t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hd (t : ℝ) : deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
    simp (disch := fun_prop) [f]
    ring
  have h : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hd]
    exact sub_nonneg.mpr (cos_quartic (interior_subset ht))
  have hz : f 0 = 0 := by simp [f]
  exact sub_nonneg.mp (hz.symm.trans_le (h (Set.mem_Ici.mpr le_rfl) hx hx))

private theorem cos_sextic {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f (t : ℝ) := Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hd (t : ℝ) : deriv f t = t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := by
    simp (disch := fun_prop) [f]
    ring
  have h : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hd]
    exact sub_nonneg.mpr (sin_quintic (interior_subset ht))
  have hz : f 0 = 0 := by simp [f]
  exact sub_nonneg.mp (hz.symm.trans_le (h (Set.mem_Ici.mpr le_rfl) hx hx))

/-- Błąd po odjęciu wyrazu czwartego rzędu, bez ograniczenia na kąt x. -/
theorem one_axis_remainder (x : ℝ) :
    0 ≤ (2 * Real.sin (x / 2)) ^ 2 - x ^ 2 + x ^ 4 / 12 ∧
    (2 * Real.sin (x / 2)) ^ 2 - x ^ 2 + x ^ 4 / 12 ≤ x ^ 6 / 360 := by
  have h := cos_sextic (abs_nonneg x)
  have g := cos_quartic (abs_nonneg x)
  rw [Real.cos_abs, show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring,
    show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs] at h
  rw [Real.cos_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs] at g
  have e := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at e
  constructor <;> linarith

/-- Nierówność Jordana w całym domkniętym zakresie Nyquista. -/
theorem one_axis_coercive (x : ℝ) (hx : |x| ≤ Real.pi) :
    x ^ 2 ≤ Real.pi ^ 2 / 4 * (2 * Real.sin (x / 2)) ^ 2 := by
  have hp := Real.pi_pos
  have hc := Real.cos_le_one_sub_mul_cos_sq hx
  have e := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at e
  rw [e] at hc
  field_simp at hc
  linarith

end SeedCore.V5.B8Green

end

/-! # B8.1. Przeniesienie błędu symbolu na jego odwrotność -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

/-- R to dodatnia wartość własna w kontinuum, L to dodatnia wartość
po skalowaniu, t to kwadrat kroku. B jest współczynnikiem defektu.
Wszystkie przesłanki dotyczą samego symbolu przed odwróceniem. -/
theorem reciprocal_estimate {L R t B : ℝ} (hl : 0 < L) (hr : 0 < R) (ht : 0 < t)
    (hj : R ≤ Real.pi ^ 2 / 4 * L) (hg : 0 ≤ R - L)
    (hb : 0 ≤ B) (hbr : B ≤ R ^ 2 / 12)
    (hq : 0 ≤ L - R + t * B) (hrm : L - R + t * B ≤ t ^ 2 * R ^ 3 / 360) :
    0 ≤ L⁻¹ - R⁻¹ ∧ L⁻¹ - R⁻¹ ≤ Real.pi ^ 2 / 48 * t ∧
    |L⁻¹ - R⁻¹ - t * (B / R ^ 2)| ≤ Real.pi ^ 2 / 576 * t ^ 2 * R := by
  have hp := Real.pi_pos
  have he : L⁻¹ - R⁻¹ = (R - L) / (R * L) := by field_simp
  have hpos : 0 ≤ L⁻¹ - R⁻¹ := by rw [he]; exact div_nonneg hg (by positivity)
  have he₁ : L⁻¹ - R⁻¹ ≤ Real.pi ^ 2 / 48 * t := by
    rw [he, div_le_iff₀ (by positivity : 0 < R * L)]
    calc
      _ ≤ t * B := by linarith
      _ ≤ t * (R ^ 2 / 12) := mul_le_mul_of_nonneg_left hbr ht.le
      _ = t * R / 12 * R := by ring
      _ ≤ t * R / 12 * (Real.pi ^ 2 / 4 * L) := mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  have he₂ : L⁻¹ - R⁻¹ - t * (B / R ^ 2) =
      t * B / R * (L⁻¹ - R⁻¹) - (L - R + t * B) / (R * L) := by
    field_simp
    ring
  have hmul : t * B / R * (L⁻¹ - R⁻¹) ≤ Real.pi ^ 2 / 576 * t ^ 2 * R := by
    calc
      _ ≤ t * R / 12 * (Real.pi ^ 2 / 48 * t) := by
        apply mul_le_mul _ he₁ hpos (by positivity)
        rw [div_le_iff₀ hr]
        exact (mul_le_mul_of_nonneg_left hbr ht.le).trans_eq (by ring)
      _ = _ := by ring
  have hrem : (L - R + t * B) / (R * L) ≤ Real.pi ^ 2 / 576 * t ^ 2 * R := by
    rw [div_le_iff₀ (by positivity : 0 < R * L)]
    calc
      _ ≤ t ^ 2 * R ^ 3 / 360 := hrm
      _ ≤ t ^ 2 * R ^ 2 / 144 * R := by
        linarith [show 0 ≤ t ^ 2 * R ^ 3 by positivity]
      _ ≤ t ^ 2 * R ^ 2 / 144 * (Real.pi ^ 2 / 4 * L) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  refine ⟨hpos, he₁, ?_⟩
  rw [he₂, abs_le]
  exact ⟨by linarith [mul_nonneg (show 0 ≤ t * B / R by positivity) hpos],
    (sub_le_self _ (div_nonneg hq (by positivity))).trans hmul⟩

end SeedCore.V5.B8Green

end

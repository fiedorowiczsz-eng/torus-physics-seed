import SeedCore.V5.Optics.B5ShapiroJet

/-!
Oszacowanie kroku iloczynu macierzy. Błąd składowej diagonalnej
otrzymuje dodatkowy czynnik od amplitudy odbitej. Szacowanie obu
składowych tą samą normą zgubiłoby jeden rząd dokładności.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

namespace Jet

open ComplexConjugate

theorem a_le_size (X : Jet) : ‖X.a‖ ≤ X.size :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem rb_le_defect (X : Jet) (s : ℝ) : ‖X.rb s‖ ≤ X.defect s :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem ra_bound (X Y : Jet) (s t : ℝ) :
    ‖(X.join Y).ra (s + t)‖ ≤ ‖X.ra s‖ * Y.size + X.size * ‖Y.ra t‖ +
      X.defect s * ‖Y.b‖ + ‖X.b‖ * (Y.defect t + 2 * |s| * ‖Y.b‖) := by
  have h : ‖Y.rb t + 2 * Complex.I * s * Y.b‖ ≤ Y.defect t + 2 * |s| * ‖Y.b‖ := by
    refine (norm_add_le _ _).trans ?_
    simpa using add_le_add_left (Y.rb_le_defect t) (2 * |s| * ‖Y.b‖)
  rw [ra_join]
  have h4 (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
  refine (h4 _ _ _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left Y.a_le_size (norm_nonneg _))
    (mul_le_mul_of_nonneg_right X.a_le_size (norm_nonneg _)))
    (mul_le_mul_of_nonneg_right (X.rb_le_defect s) (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))

/-- Przy dzieleniu przez α jego moduł nie powiększa błędu. -/
theorem Represents.diag_phase {X : Jet} {w : ℝ} {L : List (ℝ × ℝ)}
    (hx : X.Represents w L) (hw : OpenBand w) (s : ℝ) :
    |(X.da / X.a).im - s| ≤ ‖X.ra s‖ := by
  have h := (hx.bounds hw).1
  have hn : X.a ≠ 0 := norm_pos_iff.mp (by linarith)
  calc
    _ = |(X.da / X.a - Complex.I * (s : ℂ)).im| := by simp
    _ ≤ ‖X.da / X.a - Complex.I * (s : ℂ)‖ := Complex.abs_im_le_norm _
    _ = ‖X.ra s‖ / ‖X.a‖ := by rw [← norm_div, ra, sub_div, mul_div_cancel_right₀ _ hn]
    _ ≤ ‖X.ra s‖ := div_le_self (norm_nonneg _) h

/-- Niezmiennik prefiksu o i komórkach i długości optycznej s.
Parametry a,c,d są wspólnymi oszacowaniami dla całego stosu. -/
structure Prefix (X : Jet) (s i a c d : ℝ) : Prop where
  small : X.size ≤ 1 + 4 * i * a
  total : X.defect s ≤ 4 * i * c
  diag : ‖X.ra s‖ ≤ 2 * i * d

theorem prefix_nil (a c d : ℝ) : (Jet.mk 1 0 0 0).Prefix 0 0 a c d := by
  constructor <;> simp [size, defect, ra, rb]

private theorem grow {x y a i d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hi : 4 * i * a ≤ 1) (hx : x ≤ 2 * i * d) (hy : y ≤ x * (1 + 2 * a) + d) :
    y ≤ 2 * (i + 1) * d := by
  have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ 1 + 2 * a by positivity)
  have he := mul_le_mul_of_nonneg_right hi hd
  linarith

theorem Prefix.append {X Y : Jet} {s t a c d i : ℝ}
    (hx : X.Prefix s i a c d) (hna : 1 ≤ ‖X.a‖)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hi : 4 * i * a ≤ 1) (hdiag : 2 * a + 8 * i * c * a ≤ d)
    (hsize : Y.size ≤ 1 + 2 * a) (hb : ‖Y.b‖ ≤ a) (hr : ‖Y.ra t‖ ≤ a)
    (hdef : Y.defect t + 2 * |s| * ‖Y.b‖ ≤ c) :
    (X.join Y).Prefix (s + t) (i + 1) a c d := by
  have hs : X.size ≤ 2 := by linarith [hx.small]
  have hv : ‖X.b‖ ≤ 4 * i * a := by
    have hu := hx.small
    unfold size at hu
    linarith
  constructor
  · have hh := (size_join X Y).trans (mul_le_mul_of_nonneg_left hsize X.size_nonneg)
    linarith [hx.small, mul_le_mul_of_nonneg_right hs ha]
  · have hu := (defect_join X Y s t).trans (add_le_add
      (mul_le_mul_of_nonneg_left hsize (X.defect_nonneg s))
      ((mul_le_mul_of_nonneg_left hdef X.size_nonneg).trans (mul_le_mul_of_nonneg_right hs hc)))
    have hh := grow ha (show 0 ≤ 2 * c by positivity) hi
      (show X.defect s ≤ 2 * i * (2 * c) by linarith [hx.total]) hu
    linarith
  · apply grow ha hd hi hx.diag
    have hu := (ra_bound X Y s t).trans (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hsize (norm_nonneg _))
      (mul_le_mul hs hr (norm_nonneg _) (by norm_num)))
      ((mul_le_mul_of_nonneg_left hb (X.defect_nonneg s)).trans
        (mul_le_mul_of_nonneg_right hx.total ha)))
      ((mul_le_mul_of_nonneg_left hdef (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hv hc)))
    linarith

end Jet

end SeedCore.V5.B5Shapiro

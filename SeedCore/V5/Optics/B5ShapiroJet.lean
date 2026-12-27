import SeedCore.V5.Optics.B5ShapiroPower
import SeedCore.V5.Optics.B5ShapiroResponse

/-!
Pierwsza kolumna macierzy przenoszenia i jej pochodna po częstości.
Przy składaniu odejmujemy idealny obrót o zadanej długości optycznej.
Oszacowanie zachowuje mały czynnik przy amplitudzie odbitej komórki.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open ComplexConjugate Filter Topology

structure Jet where
  a : ℂ
  b : ℂ
  da : ℂ
  db : ℂ

namespace Jet

def join (X Y : Jet) : Jet where
  a := X.a * Y.a + X.b * conj Y.b
  b := X.a * Y.b + X.b * conj Y.a
  da := X.da * Y.a + X.a * Y.da + (X.db * conj Y.b + X.b * conj Y.db)
  db := X.da * Y.b + X.a * Y.db + (X.db * conj Y.a + X.b * conj Y.da)

def size (X : Jet) : ℝ := ‖X.a‖ + ‖X.b‖
def ra (X : Jet) (s : ℝ) : ℂ := X.da - Complex.I * (s : ℂ) * X.a
def rb (X : Jet) (s : ℝ) : ℂ := X.db + Complex.I * (s : ℂ) * X.b
def defect (X : Jet) (s : ℝ) : ℝ := ‖X.ra s‖ + ‖X.rb s‖

theorem size_nonneg (X : Jet) : 0 ≤ X.size := by unfold size; positivity
theorem defect_nonneg (X : Jet) (s : ℝ) : 0 ≤ X.defect s := by unfold defect; positivity

theorem size_join (X Y : Jet) : (X.join Y).size ≤ X.size * Y.size := by
  have ha := norm_add_le (X.a * Y.a) (X.b * conj Y.b)
  have hb := norm_add_le (X.a * Y.b) (X.b * conj Y.a)
  simp only [norm_mul, Complex.norm_conj] at ha hb
  simp only [join, size]
  linarith

theorem ra_join (X Y : Jet) (s t : ℝ) :
    (X.join Y).ra (s + t) = X.ra s * Y.a + X.a * Y.ra t + X.rb s * conj Y.b +
      X.b * conj (Y.rb t + 2 * Complex.I * s * Y.b) := by
  simp only [join, ra, rb, Complex.ofReal_add, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  ring

theorem rb_join (X Y : Jet) (s t : ℝ) :
    (X.join Y).rb (s + t) = X.ra s * Y.b + X.a * (Y.rb t + 2 * Complex.I * s * Y.b) +
      X.rb s * conj Y.a + X.b * conj (Y.ra t) := by
  simp only [join, ra, rb, Complex.ofReal_add, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

private theorem norm_four (a b c d : ℂ) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)

theorem defect_join (X Y : Jet) (s t : ℝ) :
    (X.join Y).defect (s + t) ≤
      X.defect s * Y.size + X.size * (Y.defect t + 2 * |s| * ‖Y.b‖) := by
  rw [defect, ra_join, rb_join]
  refine (add_le_add (norm_four _ _ _ _) (norm_four _ _ _ _)).trans ?_
  have h : ‖Y.rb t + 2 * Complex.I * s * Y.b‖ ≤ ‖Y.rb t‖ + 2 * |s| * ‖Y.b‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    simp
  simp only [norm_mul, Complex.norm_conj, defect, size]
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg X.a),
    mul_le_mul_of_nonneg_left h (norm_nonneg X.b)]

/-- Zgodność z kolumną rzeczywistego stosu i obiema pochodnymi. -/
structure Represents (X : Jet) (w : ℝ) (L : List (ℝ × ℝ)) : Prop where
  value : scatter w L = (X.a, X.b)
  first : HasDerivAt (fun z => (scatter z L).1) X.da w
  second : HasDerivAt (fun z => (scatter z L).2) X.db w

variable {X Y : Jet} {w : ℝ} {L R : List (ℝ × ℝ)}

theorem represents_nil (hw : OpenBand w) : (Jet.mk 1 0 0 0).Represents w [] := by
  refine ⟨scatter_nil hw, (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq ?_,
    (hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hw.near] with z hz
    exact congrArg Prod.fst (scatter_nil hz)
  · filter_upwards [hw.near] with z hz
    exact congrArg Prod.snd (scatter_nil hz)

theorem Represents.append (hx : X.Represents w L) (hy : Y.Represents w R) (hw : OpenBand w) :
    (X.join Y).Represents w (L ++ R) := by
  have ha := (hx.first.mul hy.first).add (hx.second.mul (conj_derivative hy.second))
  have hb := (hx.first.mul hy.second).add (hx.second.mul (conj_derivative hy.first))
  refine ⟨?_, (ha.congr_deriv ?_).congr_of_eventuallyEq ?_,
    (hb.congr_deriv ?_).congr_of_eventuallyEq ?_⟩
  · rw [scatter_append hw, hx.value, hy.value]
    rfl
  · simp only [hx.value, hy.value, join]
  · filter_upwards [hw.near] with z hz
    exact congrArg Prod.fst (scatter_append hz L R)
  · simp only [hx.value, hy.value, join]
  · filter_upwards [hw.near] with z hz
    exact congrArg Prod.snd (scatter_append hz L R)

theorem Represents.bounds (hx : X.Represents w L) (hw : OpenBand w) :
    1 ≤ ‖X.a‖ ∧ X.size ≤ 1 + 2 * ‖X.b‖ := by
  have hh := scatter_normSq hw L
  rw [hx.value, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hh
  dsimp only at hh
  unfold size
  constructor <;> nlinarith [norm_nonneg X.a, norm_nonneg X.b]

theorem Represents.phase_bound (hx : X.Represents w L) (hw : OpenBand w) (s : ℝ) :
    |(X.da / X.a).im - s| ≤ X.defect s := by
  have h := (hx.bounds hw).1
  have hn : X.a ≠ 0 := norm_pos_iff.mp (by linarith)
  calc
    _ = |(X.da / X.a - Complex.I * (s : ℂ)).im| := by simp
    _ ≤ ‖X.da / X.a - Complex.I * (s : ℂ)‖ := Complex.abs_im_le_norm _
    _ = ‖X.ra s‖ / ‖X.a‖ := by rw [← norm_div, ra, sub_div, mul_div_cancel_right₀ _ hn]
    _ ≤ ‖X.ra s‖ := div_le_self (norm_nonneg _) h
    _ ≤ _ := le_add_of_nonneg_right (norm_nonneg _)

end Jet

end SeedCore.V5.B5Shapiro

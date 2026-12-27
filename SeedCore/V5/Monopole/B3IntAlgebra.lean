import SeedCore.V5.Monopole.B3IntBase

/-!
# Dwa potencjały Diraca

Dla s = ±1 forma (x dy − y dx) / (z + s) jest regularna poza jednym
biegunem. Poniżej sprawdzamy rachunek krzywizny na płaszczyźnie stycznej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Int

/-- Wyznacznik rzutów na płaszczyznę równika. -/
def minorXY (n u : Space) : ℝ := n 0 * u 1 - n 1 * u 0

def tangent (n u : Space) : Prop := n 0 * u 0 + n 1 * u 1 + n 2 * u 2 = 0

def potential (s : ℝ) (n v : Space) : ℝ :=
  minorXY n v / (n 2 + s)

/-- Pochodna potencjału dla prędkości u i zmiany w argumentu v. -/
def potentialD (s : ℝ) (n u v w : Space) : ℝ :=
  ((minorXY u v + minorXY n w) * (n 2 + s) - minorXY n v * u 2) / (n 2 + s) ^ 2

theorem unit_coordinates {n : Space} (hn : ‖n‖ = 1) :
    n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
  rw [← space_norm_sq, hn, one_pow]

/-- Składowa z iloczynu wektorowego dwóch wektorów stycznych. -/
theorem minorXY_tangent {n u v : Space} (hn : ‖n‖ = 1) (hu : tangent n u)
    (hv : tangent n v) : minorXY u v = n 2 * det3 n u v := by
  have he := unit_coordinates hn
  unfold tangent at hu hv
  unfold minorXY det3
  linear_combination
    (n 0 * v 1 - n 1 * v 0) * hu - (n 0 * u 1 - n 1 * u 0) * hv -
    (u 0 * v 1 - u 1 * v 0) * he

/-- Różniczka zewnętrzna potencjału jest zorientowaną formą pola sfery. -/
theorem potentialD_sub {s : ℝ} {n u v : Space} (w : Space)
    (hs : s ^ 2 = 1) (hz : n 2 + s ≠ 0) (hn : ‖n‖ = 1)
    (hu : tangent n u) (hv : tangent n v) :
    potentialD s n u v w - potentialD s n v u w = det3 n u v := by
  have h := minorXY_tangent hn hu hv
  unfold potentialD
  rw [← sub_div, div_eq_iff (pow_ne_zero 2 hz)]
  unfold minorXY det3 at h ⊢
  linear_combination
    (n 2 + 2 * s) * h -
    (n 0 * (u 1 * v 2 - u 2 * v 1) +
      n 1 * (u 2 * v 0 - u 0 * v 2) +
      n 2 * (u 0 * v 1 - u 1 * v 0)) * hs

end SeedCore.V5.B3Int

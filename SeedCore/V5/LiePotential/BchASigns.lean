import SeedCore.V5.LiePotential.BchACut

/-!
# Zmiana znaku na pojedynczym boku

Dwie osie mają rzeczywiste współrzędne pozadiagonalne 24/25 i 336/625.
Stosunek wynosi 25/14. Dwa pozostałe boki są diagonalne. Każda zmiana
znaku na pierwszym boku przesuwa jego logarytm o nieparzystą wielokrotność
π/q. Żadna całkowita liczba przesunięć na drugim boku tego nie wyrówna.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

open SeedCore.V5.B1Restrict (axis)
variable {u : SeedPair} {q t : ℝ} {Y : Color}

def secondTilt : SeedPair := (7 / 25, 24 / 25)

theorem secondTilt_unit : normSq secondTilt = 1 := by
  norm_num [normSq, secondTilt, norm_div]

def mark (q w : ℝ) (u : SeedPair) : Color := (w * (Real.pi / 100) / q) • fromSeed u

theorem mark_closed (q : ℝ) :
    mark q 14 tilt + mark q (196/25) north =
      mark q 25 secondTilt + mark q 25 north := by
  apply Subtype.ext
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [mark, fromSeed, Submodule.coe_add, Submodule.coe_smul, Matrix.add_apply,
      Matrix.smul_apply, Complex.real_smul, blochHiggs_explicit, north, tilt, secondTilt] <;> ring

def shift (q : ℝ) (k : ℤ) (u : SeedPair) : Color :=
  ((Real.pi / q) * (k : ℝ)) • fromSeed u

theorem mark_link (hu : normSq u = 1) (hq : q ≠ 0) (t : ℝ) :
    link q (mark q t u) = hopfRot (t * (Real.pi / 100)) u := by
  rw [mark,link_axis hu,mul_div_cancel₀ _ hq]

theorem mark_sine (ht : 0 < t) (ht' : t < 100) :
    Real.sin (t * (Real.pi / 100)) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'

theorem color_sub_smul (s t : ℝ) (Z : Color) : (s-t) • Z = s • Z - t • Z :=
  sub_smul s t Z

theorem plus_shift (hu : normSq u = 1) (hq : q ≠ 0) (ht : 0 < t) (ht' : t < 100)
    (he : link q Y = link q (mark q t u)) : ∃ k : ℤ, Y - mark q t u = shift q (2*k) u := by
  rw [mark_link hu hq] at he
  have ha := logarithm_on_axis hu (mark_sine ht ht') he
  rw [ha, link_axis hu] at he
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod hu _ _).mp he
  refine ⟨k,?_⟩
  rw [ha, mark, shift, ← color_sub_smul]
  congr 1
  push_cast
  field_simp
  linarith

theorem minus_shift (hu : normSq u = 1) (hq : q ≠ 0) (ht : 0 < t) (ht' : t < 100)
    (he : link q Y = -link q (mark q t u)) : ∃ k : ℤ, Y - mark q t u = shift q (2*k+1) u := by
  have hs : Real.sin (t * (Real.pi / 100) + Real.pi) ≠ 0 := by
    rw [Real.sin_add_pi]
    exact neg_ne_zero.mpr (mark_sine ht ht')
  have hp : hopfRot (t * (Real.pi / 100) + Real.pi) u = -link q (mark q t u) := by
    rw [← hopf_add hu, hopf_pi, mark_link hu hq, Matrix.mul_neg, Matrix.mul_one]
  rw [← hp] at he
  have ha := logarithm_on_axis hu hs he
  rw [ha, link_axis hu] at he
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod hu _ _).mp he
  refine ⟨k,?_⟩
  rw [ha, mark, shift, ← color_sub_smul]
  congr 1
  push_cast
  field_simp
  linarith

theorem signed_shift (hu : normSq u = 1) (hq : q ≠ 0) (ht : 0 < t) (ht' : t < 100)
    (he : link q Y = link q (mark q t u) ∨ link q Y = -link q (mark q t u)) :
    ∃ k : ℤ, Y - mark q t u = shift q k u := by
  rcases he with h | h
  · obtain ⟨k,hk⟩ := plus_shift hu hq ht ht' h
    exact ⟨_,hk⟩
  · obtain ⟨k,hk⟩ := minus_shift hu hq ht ht' h
    exact ⟨_,hk⟩

def off (X : Color) : ℝ := (X.val 0 1).re

theorem off_add (X Y : Color) : off (X+Y) = off X + off Y := rfl

theorem off_shift (q : ℝ) (k : ℤ) (u : SeedPair) :
    off (shift q k u) = Real.pi / q * k * (blochHiggs u 0 1).re := by
  simp [off,shift,fromSeed,Complex.real_smul]

theorem parity_gap (hq : q ≠ 0) (k l m p : ℤ) :
    shift q (2*k+1) tilt + shift q l north ≠ shift q m secondTilt + shift q p north := by
  intro he
  have h := congrArg off he
  simp only [off_add, off_shift] at h
  norm_num [blochHiggs_explicit, north, tilt, secondTilt] at h
  have hn := div_ne_zero Real.pi_pos.ne' hq
  have hh : (25 : ℝ) * (2*k+1) = 14*m := by
    apply mul_left_cancel₀ hn
    linear_combination (625/24) * h
  have hz : (25 : ℤ) * (2*k+1) = 14*m := by exact_mod_cast hh
  omega

end SeedCore.V5.BchA

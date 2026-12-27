import SeedCore.V5.LiePotential.BchASigns
import SeedCore.V5.LiePotential.BchAPolar
import SeedCore.L3_LatticeHodge

/-!
# Rzeczywisty gradient wykluczający zmianę znaku

Wystarczy jedna krawędź o odwróconym znaku i jedna poprzeczna oś.
Pozostałe znaki na kracie mogą być dowolne. Zadajemy potencjał węzłowy,
więc jego gradient ma zerową rotację również na wszystkich innych ścianach.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3}

def gradient (f : Sites n → Color) : Potential n := fun i z => f (after i z) - f z

theorem gradient_zero (f : Sites n → Color) : energy (gradient f) = 0 := by
  apply (energy_zero_iff _).mpr
  intro i j z
  rw [curl, gradient, gradient, gradient, gradient, SeedCore.L3_LatticeHodge.after_comm i j]
  abel

theorem step_coord (ha : 1 < n a) (x : Sites n) : after a x a ≠ x a := by
  rw [after,Function.update_self]
  intro h
  have he : (1 : Fin (n a)) = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have he' := congrArg Fin.val he
  rw [Fin.val_one',Nat.mod_eq_of_lt ha,Fin.val_zero] at he'
  exact Nat.one_ne_zero he'

def signTest (q : ℝ) (a b : Fin 3) (x : Sites n) : Potential n :=
  gradient fun y =>
    if y a = x a then (if y b = x b then 0 else mark q 25 north)
    else (if y b = x b then mark q 14 tilt else mark q 14 tilt + mark q (196/25) north)

theorem signTest_edges (q : ℝ) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) (x : Sites n) :
    let A := signTest q a b x
    A a x = mark q 14 tilt ∧ A b (after a x) = mark q (196/25) north ∧
    A a (after b x) = mark q 25 secondTilt ∧ A b x = mark q 25 north := by
  have h₁ := step_coord ha x
  have h₂ := step_coord hb x
  simp only [after,Function.update_self] at h₁ h₂
  simp [signTest,gradient,after,hab,Ne.symm hab,h₁,h₂]
  rw [mark_closed,add_sub_cancel_right]

/-- Żadne wybory gałęzi na trzech pozostałych krawędziach nie mogą
skompensować zmiany znaku na krawędzi (a,x). -/
theorem signed_curl_gap (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    {x : Sites n} {B : Potential n}
    (hne : link q (B a x) = -link q (signTest q a b x a x))
    (hl : ∀ i y, link q (B i y) = link q (signTest q a b x i y) ∨
      link q (B i y) = -link q (signTest q a b x i y)) : curl B a b x ≠ 0 := by
  intro hz
  let A := signTest q a b x
  have hA : energy A = 0 := gradient_zero _
  have hd : curl (B-A) a b x = 0 := by
    rw [curl_sub,hz,(energy_zero_iff _).mp hA,sub_zero]
  have h := (curl_zero_iff _ _ _ _).mp hd
  obtain ⟨e₁,e₂,e₃,e₄⟩ := signTest_edges q hab ha hb x
  have h₂ := hl b (after a x)
  have h₃ := hl a (after b x)
  have h₄ := hl b x
  simp only [A, Pi.sub_apply, e₁,e₂,e₃,e₄] at h hne h₂ h₃ h₄
  obtain ⟨k,hk⟩ := minus_shift tilt_unit hq (by norm_num : (0 : ℝ) < 14) (by norm_num) hne
  obtain ⟨l,hl'⟩ := signed_shift north_unit hq (by norm_num : (0 : ℝ) < 196/25) (by norm_num) h₂
  obtain ⟨m,hm⟩ := signed_shift secondTilt_unit hq (by norm_num : (0 : ℝ) < 25) (by norm_num) h₃
  obtain ⟨p,hp⟩ := signed_shift north_unit hq (by norm_num : (0 : ℝ) < 25) (by norm_num) h₄
  rw [hk,hl',hm,hp] at h
  exact parity_gap hq k l m p h

end SeedCore.V5.BchA

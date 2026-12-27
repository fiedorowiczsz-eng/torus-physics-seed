import SeedCore.V5.YangMills.B1YMWilson
import SeedCore.V5.YangMills.B1YMVariation
import SeedCore.V5.YangMills.B1YMProbes

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Rzeczywista różniczka plakietki SEED w obu trywializacjach.
Indeks a oznacza zorientowaną ścianę (a,a+1), jak w energii Wilsona 36A.
Znak i zamienia prędkość −iAP na hermitowski kolor A. -/

variable {n : Fin 3 → ℕ}

abbrev Faces (n : Fin 3 → ℕ) := Fin 3 → Sites n → Color

inductive Side
  | rightMC
  | leftMC

/-- Dla prawej formy Maurera–Cartana bierzemy pierwszy czynnik.
Dla lewej bierzemy ostatni, występujący z odwróconą orientacją. -/
def edge : Side → Fin 3 → Fin 3
  | .rightMC, a => a
  | .leftMC, a => a + 1

def crossDir : Side → Fin 3 → Fin 3
  | .rightMC, a => a + 1
  | .leftMC, a => a

def orientation : Side → ℝ
  | .rightMC => 1
  | .leftMC => -1

theorem orientation_ne_zero (r : Side) : orientation r ≠ 0 := by
  cases r <;> simp [orientation]

def mc : Side → Mat2 → Mat2 → Mat2
  | .rightMC, P, V => Complex.I • (V * Pᴴ)
  | .leftMC, P, V => Complex.I • (Pᴴ * V)

theorem mc_color (r : Side) {P : ℝ → Mat2} {V : Mat2} {t : ℝ}
    (hu : ∀ u, IsSU2Mat (P u)) (hd : HasDerivAt P V t) :
    mc r (P t) V ∈ colorSpace := by
  cases r with
  | rightMC =>
    exact identity_velocity (fun u => su2_mul (hu u) (su2_dagger (hu t))) (hu t).2.1
      (hd.mul_const (P t)ᴴ)
  | leftMC =>
    exact identity_velocity (fun u => su2_mul (su2_dagger (hu t)) (hu u)) (hu t).1
      (hd.const_mul (P t)ᴴ)

variable [∀ a, NeZero (n a)]

theorem loop_su2 {U : Links n} (hu : ∀ a x, IsSU2Mat (U a x)) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (plaquette U a (a+1) x) :=
  su2_mul (su2_mul (su2_mul (hu a x) (hu (a+1) (after a x)))
    (su2_dagger (hu a (after (a+1) x)))) (su2_dagger (hu (a+1) x))

/-- faceVariation z 36A używa +i, więc wstawiamy −E na wszystkich łączach. -/
def loopVelocity (U : Links n) (E : Electric n) (a : Fin 3) (x : Sites n) : Mat2 :=
  faceVariation (U a x) (U (a+1) (after a x)) (U a (after (a+1) x)) (U (a+1) x)
    (-(E a x)) (-(E (a+1) (after a x))) (-(E a (after (a+1) x))) (-(E (a+1) x))

theorem loop_rate {U : ℝ → Links n} {E : Electric n} {t : ℝ}
    (hd : ∀ d y, HasDerivAt (fun u => U u d y) (linkSpeed (U t d y) (E d y)) t)
    (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun u => plaquette (U u) a (a+1) x) (loopVelocity (U t) E a x) t := by
  have he (d : Fin 3) (y : Sites n) :
      HasDerivAt (fun u => U u d y) (twist (-(E d y)) (U t d y)) t := by
    refine (hd d y).congr_deriv ?_
    rw [twist, linkSpeed, Submodule.coe_neg, neg_mul, smul_neg, neg_smul]
  exact face_matrix_rate (he a x) (he (a+1) (after a x)) (he a (after (a+1) x)) (he (a+1) x)

theorem curl_mem (r : Side) {s : Phase n} (hs : Physical s) (E : Electric n)
    (a : Fin 3) (x : Sites n) :
    mc r (plaquette s.1.1 a (a+1) x) (loopVelocity s.1.1 E a x) ∈ colorSpace := by
  choose Γ he hu hd using fun d y => link_curve (hs d y) (E d y)
  let U : ℝ → Links n := fun t d y => Γ d y t
  have h0 : U 0 = s.1.1 := funext fun d => funext (he d)
  have hv (d : Fin 3) (y : Sites n) :
      HasDerivAt (fun t => U t d y) (linkSpeed (U 0 d y) (E d y)) 0 := by
    rw [h0]
    exact hd d y
  have h := mc_color r (fun t => loop_su2 (U := U t) (fun d y => hu d y t) a x)
    (loop_rate hv a x)
  rw [h0] at h
  exact h

def curl (r : Side) {s : Phase n} (hs : Physical s) (E : Electric n) : Faces n :=
  fun a x => ⟨_, curl_mem r hs E a x⟩

theorem curl_val (r : Side) {s : Phase n} (hs : Physical s) (E : Electric n)
    (a : Fin 3) (x : Sites n) :
    (curl r hs E a x).val =
      mc r (plaquette s.1.1 a (a+1) x) (loopVelocity s.1.1 E a x) := rfl

theorem curl_zero (r : Side) {s : Phase n} (hs : Physical s) : curl r hs 0 = 0 := by
  funext a x
  apply Subtype.ext
  cases r <;> simp [curl_val, mc, loopVelocity, faceVariation]

theorem curl_add (r : Side) {s : Phase n} (hs : Physical s) (E F : Electric n) :
    curl r hs (E + F) = curl r hs E + curl r hs F := by
  funext a x
  apply Subtype.ext
  simp only [Pi.add_apply, Submodule.coe_add, curl_val]
  have hv : loopVelocity s.1.1 (E + F) a x =
      loopVelocity s.1.1 E a x + loopVelocity s.1.1 F a x := by
    simp only [loopVelocity, faceVariation, Pi.add_apply, Submodule.coe_neg,
      Submodule.coe_add, neg_add, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub]
    abel
  rw [hv]
  cases r <;> simp [mc, Matrix.add_mul, Matrix.mul_add, smul_add]

theorem curl_smul (r : Side) {s : Phase n} (hs : Physical s) (c : ℝ) (E : Electric n) :
    curl r hs (c • E) = c • curl r hs E := by
  funext a x
  apply Subtype.ext
  simp only [Pi.smul_apply, Submodule.coe_smul, curl_val]
  have hv : loopVelocity s.1.1 (c • E) a x = c • loopVelocity s.1.1 E a x := by
    simp only [loopVelocity, faceVariation, Pi.smul_apply, Submodule.coe_neg,
      Submodule.coe_smul, ← smul_neg, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      ← smul_sub, smul_comm c]
  rw [hv]
  cases r <;> simp only [mc, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]

theorem after_ne {d : Fin 3} (hd : 1 < n d) (x : Sites n) : after d x ≠ x := by
  intro h
  have he := congrFun h d
  simp only [after, Function.update_self] at he
  have h1 : (1 : Fin (n d)) = 0 := add_left_cancel (he.trans (add_zero _).symm)
  have hn := congrArg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt hd, Fin.val_zero] at hn
  exact Nat.one_ne_zero hn

/-- Wystarczy, by badane łącze nie powtarzało się na przeciwległej krawędzi.
Nie nakładamy żadnego warunku na wartość holonomii. -/
theorem curl_edge (r : Side) {s : Phase n} (hs : Physical s) (a : Fin 3) (x : Sites n)
    (h : after (crossDir r a) x ≠ x) (A : Color) :
    curl r hs (electricTest (edge r a) x A).1 a x = orientation r • A := by
  have hab : a + 1 ≠ a := (by decide : ∀ i : Fin 3, i + 1 ≠ i) a
  have hu := loop_su2 hs a x
  apply Subtype.ext
  cases r with
  | rightMC =>
    change after (a+1) x ≠ x at h
    rw [curl_val]
    simp only [mc, loopVelocity, faceVariation, electricTest, edge, orientation, hab, h,
      ite_false, ite_true, neg_zero, Submodule.coe_zero, Submodule.coe_neg, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, sub_zero, one_smul]
    change Complex.I • ((Complex.I • ((-A.val) * plaquette s.1.1 a (a+1) x)) *
      (plaquette s.1.1 a (a+1) x)ᴴ) = A.val
    rw [Matrix.smul_mul, Matrix.mul_assoc, hu.2.1, Matrix.mul_one, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  | leftMC =>
    change after a x ≠ x at h
    have hsign : orientation .leftMC • A = -A := neg_one_smul ℝ A
    rw [curl_val, hsign, Submodule.coe_neg]
    simp only [mc, loopVelocity, faceVariation, electricTest, edge, hab.symm, h,
      ite_false, ite_true, neg_zero, Submodule.coe_zero, Submodule.coe_neg, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, sub_zero, zero_sub, Matrix.mul_neg, neg_neg]
    change Complex.I • ((plaquette s.1.1 a (a+1) x)ᴴ *
      (Complex.I • (plaquette s.1.1 a (a+1) x * A.val))) = -A.val
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hu.1, Matrix.one_mul, smul_smul,
      Complex.I_mul_I, neg_one_smul]

end SeedCore.V5.JacB

import SeedCore.V5.LiePotential.BchAField
import SeedCore.V5.YangMills.B1RestrictNoGo

/-!
# Polaryzacja i sąsiednie łącza

Dwie równoległe różne krawędzie występują w każdej wspólnej ścianie
z przeciwnymi znakami. Iloczyn ich impulsów po rotacji jest więc ujemny
po zsumowaniu, jeżeli mają co najmniej jedną wspólną ścianę.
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

open SeedCore.V5.B1Restrict (spike faceSum faceSum_zero_iff)
variable {n : Fin 3 → ℕ}

def pulse (a : Fin 3) (x : Sites n) (Z : Color) : Potential n :=
  fun i y => spike a x 1 i y • Z

theorem pulse_at (a : Fin 3) (x : Sites n) (Z : Color) : pulse a x Z a x = Z := by
  simp [pulse, spike]

theorem pulse_neg (a : Fin 3) (x : Sites n) (Z : Color) :
    pulse a x (-Z) = -pulse a x Z := by
  funext i y
  simp [pulse]

variable [∀ i, NeZero (n i)]

theorem curl_pulse (a : Fin 3) (x : Sites n) (Z : Color) (i j : Fin 3) (z : Sites n) :
    curl (pulse a x Z) i j z = flux (spike a x 1) i j z • Z := by
  apply Subtype.ext
  ext p r : 2
  simp only [curl,pulse,flux,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem curl_add (A B : Potential n) (i j : Fin 3) (x : Sites n) :
    curl (A+B) i j x = curl A i j x + curl B i j x := by
  simp only [curl, Pi.add_apply]
  abel

theorem curl_sub (A B : Potential n) (i j : Fin 3) (x : Sites n) :
    curl (A-B) i j x = curl A i j x - curl B i j x := by
  simp only [curl, Pi.sub_apply]
  abel

def curlPair (A B : Potential n) : ℝ :=
  faceSum fun i j x => trPair (curl A i j x).val (curl B i j x).val

theorem curlPair_add (A B C : Potential n) :
    curlPair (A+B) C = curlPair A C + curlPair B C := by
  simp only [curlPair, faceSum, curl_add, Submodule.coe_add, trPair_add_left, Finset.sum_add_distrib]

theorem curlPair_self (A : Potential n) : energy A = curlPair A A / 4 := rfl

theorem polar (A B : Potential n) : energy (A+B) - energy (A-B) = curlPair A B := by
  have he (X Y : Color) :
      trPair (X+Y).val (X+Y).val - trPair (X-Y).val (X-Y).val =
        4 * trPair X.val Y.val := by
    simp only [Submodule.coe_add, Submodule.coe_sub, trPair_add_left, trPair_sub_left,
      trPair_add, trPair_sub, trPair_comm Y.val X.val]
    ring
  rw [energy, energy, ← sub_div, ← SeedCore.V5.B1Restrict.faceSum_sub]
  simp only [curl_add, curl_sub, he, faceSum, curlPair, ← Finset.mul_sum]
  ring

theorem spike_product_nonpos {a : Fin 3} {x y : Sites n} (hne : x ≠ y)
    (i j : Fin 3) (z : Sites n) :
    flux (spike a x 1) i j z * flux (spike a y 1) i j z ≤ 0 := by
  have he (j : Fin 3) (hj : j ≠ a) :
      flux (spike a x 1) a j z * flux (spike a y 1) a j z ≤ 0 := by
    have h (z w : Sites n) :
        ((if z = x then (1 : ℝ) else 0) - (if w = x then 1 else 0)) *
        ((if z = y then 1 else 0) - (if w = y then 1 else 0)) ≤ 0 := by
      split_ifs <;> norm_num <;> grind
    simpa [flux, spike, hj] using h z (after j z)
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · simp [hj, flux]
    exact he j hj
  by_cases hj : j = a
  · subst j
    rw [flux_skew, flux_skew (spike a y 1), neg_mul_neg]
    exact he i hi
  simp [flux, spike, hi, hj]

theorem pulse_product (a : Fin 3) (x y : Sites n) (Z : Color)
    (i j : Fin 3) (z : Sites n) :
    trPair (curl (pulse a x Z) i j z).val (curl (pulse a y Z) i j z).val =
      (flux (spike a x 1) i j z * flux (spike a y 1) i j z) * trPair Z.val Z.val := by
  rw [curl_pulse,curl_pulse,Submodule.coe_smul,Submodule.coe_smul,
    trPair_smul_left,trPair_smul,mul_assoc]

/-- Lewe i prawe łącze mogą leżeć na torusie o okresie dwa. Wtedy
wspólnych ścian może być więcej, lecz nie następuje znoszenie znaków. -/
theorem pulse_pair_ne {a b : Fin 3} (hab : b ≠ a) {x : Sites n} (hx : after b x ≠ x)
    {Z : Color} (hz : Z ≠ 0) : curlPair (pulse a (after b x) Z) (pulse a x Z) ≠ 0 := by
  let F := fun (i j : Fin 3) (z : Sites n) =>
    trPair (curl (pulse a (after b x) Z) i j z).val (curl (pulse a x Z) i j z).val
  have hl (i j : Fin 3) (z : Sites n) : 0 ≤ -F i j z := by
    have h := spike_product_nonpos (a := a) hx i j z
    unfold F
    rw [pulse_product]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h (trPair_nonneg Z))
  intro he
  change faceSum F = 0 at he
  have hn : faceSum (fun i j z => -F i j z) = 0 := by
    simpa only [faceSum, Finset.sum_neg_distrib, neg_eq_zero] using he
  have h := (faceSum_zero_iff (F := fun i j z => -F i j z) hl).mp hn a b x
  have hxy := Ne.symm hx
  simp only [F,pulse_product] at h
  simp [flux, spike, hab, hx, hxy] at h
  exact (trPair_pos hz).ne' h

end SeedCore.V5.BchA

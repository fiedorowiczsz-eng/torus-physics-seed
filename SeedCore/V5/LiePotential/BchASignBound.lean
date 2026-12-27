import SeedCore.V5.LiePotential.BchAMirror
import SeedCore.V5.LiePotential.BchALower

/-!
# Jawna odległość od zera dla kwadratu z odbicia

Trzy razy składowa X rotacji pomnożona przez q jest nieparzystą
wielokrotnością π. Jedna niezorientowana ściana kosztuje więc co
najmniej π²/(18q²), niezależnie od wszystkich liczb gałęzi.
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

namespace Mirror

theorem off_pair (A : Color) : trPair A.val (fromSeed X).val = off A := by
  have he := congrArg Complex.re (congrFun (congrFun (herm A) 0) 1)
  simp only [conjTranspose_apply,Complex.star_def,Complex.conj_re] at he
  simp [trPair,off,fromSeed,X_spec.2,pauli,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  linarith

theorem off_le (A : Color) : off A ^ 2 ≤ lengthSq A := by
  have hu : trPair (fromSeed X).val (fromSeed X).val = 1 := SeedCore.V5.B1Restrict.axis_self X_spec.1
  have hn := trPair_nonneg (A - off A • fromSeed X)
  simp only [Submodule.coe_sub,Submodule.coe_smul,trPair_sub_left,trPair_sub,trPair_smul_left,
    trPair_smul,trPair_comm (fromSeed X).val A.val,hu,off_pair] at hn
  unfold lengthSq
  nlinarith

theorem off_sub (A B : Color) : off (A-B) = off A - off B := rfl

theorem parity_bound {q : ℝ} (hq : q ≠ 0) (k l m p : ℤ) :
    Real.pi^2 / 9 ≤ q^2 * lengthSq
      (shift q (2*k+1) X + shift q l Y - shift q m C - shift q p D) := by
  let Z := shift q (2*k+1) X + shift q l Y - shift q m C - shift q p D
  let M : ℤ := 3*(2*k+1)-2*(m+p)
  have he : 3 * q * off Z = Real.pi * (M : ℝ) := by
    simp only [Z,off_sub,off_add,off_shift,X_spec.2,Y_spec.2,C_spec.2,D_spec.2]
    norm_num [pauli,M]
    field_simp
    ring
  have hi : (1 : ℝ) ≤ (M : ℝ)^2 := by
    have hm : 1 ≤ M ∨ M ≤ -1 := by unfold M; omega
    rcases hm with h | h
    · have h' : (1 : ℝ) ≤ M := by exact_mod_cast h
      nlinarith
    · have h' : (M : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith
  have hl := mul_le_mul_of_nonneg_left hi (sq_nonneg Real.pi)
  rw [← mul_pow,← he] at hl
  change _ ≤ q^2 * lengthSq Z
  exact le_trans (by linarith : Real.pi^2 / 9 ≤ q^2 * off Z ^ 2)
    (mul_le_mul_of_nonneg_left (off_le Z) (sq_nonneg q))

end Mirror

end SeedCore.V5.BchA

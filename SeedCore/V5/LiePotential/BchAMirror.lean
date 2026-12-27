import SeedCore.V5.LiePotential.BchAPauli
import SeedCore.V5.LiePotential.BchASigns

/-!
# Kwadrat o dwóch jednocześnie zamkniętych rotacjach

Współrzędne kierunków X,Y,C,D spełniają 2X+Y = 2C+D. Druga para
powstaje przez odbicie w płaszczyźnie o normalnej (−1,2,−1). Dla kątów
π/2 oraz π/4 odbicie i zamiana kolejności zachowują również iloczyn
wykładniczy. Zmiana znaku na X prowadzi do sprzeczności parzystości.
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

open SeedCore.L5_JRCurrent (turn turn_hopf)
variable {q : ℝ}

theorem sums (q : ℝ) :
    mark q 50 X + mark q 25 Y = mark q 50 C + mark q 25 D := by
  apply Subtype.ext
  ext i j : 2
  simp only [mark,Submodule.coe_add,Submodule.coe_smul,Matrix.add_apply,Matrix.smul_apply,
    Complex.real_smul,fromSeed,X_spec.2,Y_spec.2,C_spec.2,D_spec.2]
  fin_cases i <;> fin_cases j <;> norm_num [pauli] <;> ring

theorem reflected_product (r : ℝ) :
    (Complex.I • blochHiggs X) * ((r : ℂ) • (1 : Mat2) + ((r : ℂ) * Complex.I) • blochHiggs Y) =
      ((r : ℂ) • (1 : Mat2) + ((r : ℂ) * Complex.I) • blochHiggs D) * (Complex.I • blochHiggs C) := by
  rw [X_spec.2,Y_spec.2,C_spec.2,D_spec.2]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [pauli,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

theorem products (hq : q ≠ 0) :
    link q (mark q 50 X) * link q (mark q 25 Y) =
      link q (mark q 25 D) * link q (mark q 50 C) := by
  rw [mark_link X_spec.1 hq,mark_link Y_spec.1 hq,mark_link D_spec.1 hq,mark_link C_spec.1 hq,
    show 50 * (Real.pi / 100) = Real.pi / 2 by ring,
    show 25 * (Real.pi / 100) = Real.pi / 4 by ring,
    ← turn_hopf X_spec.1,← turn_hopf Y_spec.1,← turn_hopf D_spec.1,← turn_hopf C_spec.1]
  simp only [turn,Real.sin_pi_div_two,Real.cos_pi_div_two,Real.sin_pi_div_four,
    Real.cos_pi_div_four,Complex.ofReal_one,Complex.ofReal_zero,zero_smul,one_mul,zero_add]
  exact reflected_product _

theorem parity (hq : q ≠ 0) (k l m p : ℤ) :
    shift q (2*k+1) X + shift q l Y ≠ shift q m C + shift q p D := by
  intro he
  have h := congrArg off he
  simp only [off_add,off_shift,X_spec.2,Y_spec.2,C_spec.2,D_spec.2] at h
  norm_num [pauli] at h
  have hh : (3 : ℝ) * (2*k+1) = 2*(m+p) := by
    apply mul_left_cancel₀ (div_ne_zero Real.pi_pos.ne' hq)
    linear_combination 3 * h
  have hz : (3 : ℤ) * (2*k+1) = 2*(m+p) := by exact_mod_cast hh
  omega

end Mirror

end SeedCore.V5.BchA

import SeedCore.V5.Hydrogen.B6SpinExp
import SeedCore.L5_SO4Lie

/-!
# Zgodność z chiralnymi współrzędnymi L5_SO4Lie

Współrzędne l i a opisują antysymetryczną macierz rzeczywistą w porządku
osi sfery Focka. Tu identyfikujemy jej obraz infinitesymalny oraz działanie
na eksponencie odpowiadającej pary spinorów.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore SeedCore.L5_SO4Spin SeedCore.L5_SO4Shell
open SeedCore.L5_SpinMagneticAndNoether (sigmaMat)
open Complex (I)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Osie Pauliego w dwóch bazowych modułach SEED są identyczne. -/
theorem seed_axis (a : Fin 3) : L5_SO4Lie.spinEquiv (L5_SO4Lie.axis a) = axis a := by
  apply Subtype.ext
  apply (smul_right_inj Complex.I_ne_zero).mp
  rw [L5_SO4Lie.spin_axis_pauli]
  change (1 / 2 : ℂ) • sigmaMat a = I • ((-I) • L5_SO4Spin.J 1 a)
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  apply Matrix.ext
  intro i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [sigmaMat, L5_SO4Spin.J, Jx, Jy, Jz, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      raising_apply, lowering_apply, diagonal_apply, rung, weight] <;> ring

/-- Działanie pełnej rzeczywistej algebry so(4) przez obie chiralności. -/
def shellLie (k : ℕ) : L5_SO4Lie.so4 →ₗ⁅ℝ⁆ Op k :=
  (pairLie k).comp L5_SO4Lie.so4Equiv.toLieHom

theorem shellLie_apply (k : ℕ) (X : L5_SO4Lie.so4) :
    shellLie k X = pairLie k (L5_SO4Lie.so4Equiv X) := rfl

theorem shellLie_L (k : ℕ) (a : Fin 3) :
    shellLie k (L5_SO4Lie.L (L5_SO4Lie.axis a)) = (-I) • L k a := by
  rw [shellLie_apply, L5_SO4Lie.so4Equiv_L, seed_axis]
  exact pairLie_L k a

theorem shellLie_A (k : ℕ) (a : Fin 3) :
    shellLie k (L5_SO4Lie.A (L5_SO4Lie.axis a)) = (-I) • A k a := by
  rw [shellLie_apply, L5_SO4Lie.so4Equiv_A, seed_axis]
  exact pairLie_A k a

theorem shellLie_rotation (k : ℕ) (l a : L5_SO4Lie.V) :
    shellLie k (L5_SO4Lie.rotationEquiv (l,a)) =
      (∑ i, l i • ((-I) • L k i)) + ∑ i, a i • ((-I) • A k i) := by
  rw [L5_SO4Lie.rotation_LA, map_add, Fin.sum_univ_three, Fin.sum_univ_three]
  conv_lhs =>
    rw [L5_SO4Lie.axis_expansion l, L5_SO4Lie.axis_expansion a]
  simp only [map_add, map_smul, shellLie_L, shellLie_A]

/-- Eksponenta generatora w tych samych współrzędnych co `rotationEquiv`. -/
theorem shellLie_exp (k : ℕ) (X : L5_SO4Lie.so4) (t : ℝ) :
    (pairRep k (pairExp (t • L5_SO4Lie.so4Equiv X))).val =
      NormedSpace.exp (t • shellLie k X) :=
  pairRep_exp_smul k (L5_SO4Lie.so4Equiv X) t

end SeedCore.V5.B6Spin
end

import SeedCore.V5.Hydrogen.B6SpinGroup
import SeedCore.V5.Hydrogen.B6SpinIntegral
import SeedCore.L5_SO4Shell

/-!
# Eksponenta na pełnej powłoce

Dwa generatory chiralne komutują. Dlatego wartość reprezentacji na
parze eksponent jest eksponentą ich sumy, z dokładnym `pairLie` SEED.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix NormedSpace SeedCore.L5_SO4Spin SeedCore.L5_SO4Shell
open scoped Matrix.Norms.Operator Kronecker TensorProduct

/-- Przeniesienie eksponenty przez oba włożenia algebr czynników. -/
theorem shellAlg_exp (k : ℕ) (f : Spin k →ₐ[ℂ] Op k) (X : Spin k) :
    f (exp X) = exp (f X) :=
  NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional X

/-- Eksponenta `pairLie` jest iloczynem Kroneckera eksponent obu spinów. -/
theorem exp_pairLie (k : ℕ) (X Y : su2) :
    exp (pairLie k (X, Y)) = exp (spinLie k X) ⊗ₖ exp (spinLie k Y) := by
  rw [pairLie_apply, Matrix.exp_add_of_commute _ _ (left_right_commute k _ _),
    ← shellAlg_exp, ← shellAlg_exp, left_mul_right]

/-- Główna tożsamość dla każdej powłoki i pełnej algebry obu czynników. -/
theorem pairRep_exp (k : ℕ) (p : su2 × su2) :
    (pairRep k (pairExp p)).val = exp (pairLie k p) := by
  obtain ⟨X,Y⟩ := p
  change (spinRep k (suExp X)).val ⊗ₖ (spinRep k (suExp Y)).val = _
  rw [spinRep_exp, spinRep_exp, exp_pairLie]

theorem pairRep_exp_smul (k : ℕ) (p : su2 × su2) (t : ℝ) :
    (pairRep k (pairExp (t • p))).val = exp (t • pairLie k p) := by
  rw [pairRep_exp, map_smul]

/-- Różniczka przy jedynce daje dokładnie homomorfizm algebr z L5_SO4Shell. -/
theorem pairRep_deriv (k : ℕ) (p : su2 × su2) :
    HasDerivAt (fun t : ℝ => (pairRep k (pairExp (t • p))).val) (pairLie k p) 0 := by
  simp only [pairRep_exp_smul]
  exact matrix_exp_deriv_zero (pairLie k p)

theorem pairRep_plus (k : ℕ) (a : Fin 3) (t : ℝ) :
    (pairRep k (pairExp (t • (axis a, (0 : su2))))).val =
      exp (t • ((-Complex.I) • Jplus k a)) := by
  rw [pairRep_exp_smul, pairLie_plus]

theorem pairRep_minus (k : ℕ) (a : Fin 3) (t : ℝ) :
    (pairRep k (pairExp (t • ((0 : su2), axis a)))).val =
      exp (t • ((-Complex.I) • Jminus k a)) := by
  rw [pairRep_exp_smul, pairLie_minus]

/-- Obroty orbitalne po przekątnej. -/
theorem pairRep_L (k : ℕ) (a : Fin 3) (t : ℝ) :
    (pairRep k (pairExp (t • (axis a, axis a)))).val =
      exp (t • ((-Complex.I) • L k a)) := by
  rw [pairRep_exp_smul, pairLie_L]

/-- Przeciwne prędkości odpowiadają przeskalowanemu wektorowi Rungego–Lenza. -/
theorem pairRep_A (k : ℕ) (a : Fin 3) (t : ℝ) :
    (pairRep k (pairExp (t • (axis a, -axis a)))).val =
      exp (t • ((-Complex.I) • A k a)) := by
  rw [pairRep_exp_smul, pairLie_A]

/-- Współrzędne na tensorach prostych, we właściwej kolejności czynników. -/
theorem pairRep_tensor (k : ℕ) (g h : SU2) (u v : V k) :
    (pairRep k (g,h)).val *ᵥ tensorCoords k (u ⊗ₜ[ℂ] v) =
      tensorCoords k (((spinRep k g).val *ᵥ u) ⊗ₜ[ℂ] ((spinRep k h).val *ᵥ v)) := by
  have he : Matrix.toLin (tensorBasis k) (tensorBasis k) (pairRep k (g,h)).val (u ⊗ₜ[ℂ] v) =
      ((spinRep k g).val *ᵥ u) ⊗ₜ[ℂ] ((spinRep k h).val *ᵥ v) := by
    rw [pairRep_val, tensorBasis, Matrix.toLin_kronecker, Matrix.toLin_eq_toLin',
      TensorProduct.map_tmul, Matrix.toLin'_apply, Matrix.toLin'_apply]
  rw [← he]
  exact (Matrix.repr_toLin (tensorBasis k) (tensorBasis k) _ _).symm

end SeedCore.V5.B6Spin
end

import SeedCore.V5.Fock.B6AlmostEverywhere
import SeedCore.V5.Fock.B6IntegralSpectrum

set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal


namespace Tests

theorem k2 : 1 = scale (3/π^2) 2 := by
  rw [scale,dim,div_mul_cancel₀ _ (by positivity)]
  norm_num

theorem third_shell :
    Module.finrank ℂ (LinearMap.range (momentumLinear one_pos 2)) = 9 ∧
    (LinearMap.range (momentumLinear one_pos 2) : Set (P → ℂ)) =
      {ψ | CoulombEquation 1 (3/π^2) ψ} ∧
    energy 9 2 = -1 ∧
    Module.finrank ℂ (Module.End.eigenspace (integralOperator : Module.End ℂ H)
      ((2*π^2/3 : ℝ) : ℂ)) = 9 := by
  refine ⟨(momentum_block one_pos k2).2,(momentum_block one_pos k2).1,
    by norm_num [energy],?_⟩
  have he : 2*π^2/3 = value 2 := by norm_num [value,dim,area]
  rw [he,integral_multiplicity]
  norm_num

theorem third_rotates (x : Block 2) (R : B6Cover.SO4) :
    inMomentum one_pos R (momentum one_pos x) ((3 / π^2 : ℝ) • ∫ q, momentum one_pos x q) =
      momentum one_pos (rotateBlock R x) := momentum_rotation one_pos k2 x R

theorem same_square :
    Module.End.HasEigenvalue (pauliH_hilbert 9 : Module.End ℂ Hilbert) (-1) ∧
    (∃ ψ : P → ℂ, ψ ≠ 0 ∧ CoulombEquation 1 (3/π^2) ψ) ∧
    (∀ ψ : P → ℂ, CoulombEquation 1 (-(3/π^2)) ψ → ψ = 0) := by
  have he := pauliH_hilbert_hasEigenvalue 9 2
  rw [third_shell.2.2.1,Complex.ofReal_neg,Complex.ofReal_one] at he
  refine ⟨he,?_,fun _ h => repulsive one_pos (neg_nonpos.mpr (by positivity)) h⟩
  apply (eigen_iff_coulomb one_pos (by positivity : 0 < 3/π^2)).mp
  rw [div_mul_cancel₀ _ (by positivity)]
  norm_num
  exact he

theorem no_zero_vector : ¬ Module.End.HasEigenvalue
    (integralOperator : Module.End ℂ H) 0 := by
  rw [integral_eigen_iff]
  rintro ⟨k,h⟩
  exact (value_pos k).ne' (Complex.ofReal_eq_zero.mp h)

theorem ae_distinct :
    ∃ ψ : P → ℂ, ψ ≠ 0 ∧ CoulombAE 1 (-1) ψ ∧ ¬ CoulombEquation 1 (-1) ψ := by
  classical
  let ψ : P → ℂ := fun p => if p = 0 then 1 else 0
  have hn : ψ ≠ 0 := by
    intro he
    simpa [ψ] using congrFun he 0
  refine ⟨ψ,hn,?_,fun h => hn (repulsive one_pos (by norm_num) h)⟩
  have he : ψ =ᵐ[volume] (0 : P → ℂ) := by
    have hn0 : ∀ᵐ p : P ∂volume, p ≠ 0 := by simp [ae_iff]
    filter_upwards [hn0] with p hp
    simp [ψ,hp]
  apply (coulomb_congr he).mpr
  refine Eventually.of_forall fun p => ?_
  have heq : momentumRow (0 : P → ℂ) p = 0 := by funext q; simp [momentumRow]
  simp [CoulombAt,heq,momentumIntegral]

end Tests
end SeedCore.V5.B6Sphere

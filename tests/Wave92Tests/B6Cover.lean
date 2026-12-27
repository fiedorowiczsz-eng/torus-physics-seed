import SeedCore.V5.Hydrogen.B6CoverLie

/-!
# Próby kontrolne pokrycia

Sprawdzamy niezależne wartości macierzy, kierunek działania sprzężenia,
przeszkodę w zejściu jednego czynnika i normalizację obrotu o 2π.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover.Tests

open SeedCore.L5_SO4Lie
open Matrix
open scoped Quaternion Real

def axisI : UnitQuat :=
  ⟨⟨0, 1, 0, 0⟩, (mem_unitQuat_iff _).mpr (by simp [Quaternion.normSq_def'])⟩

def axisJ : UnitQuat :=
  ⟨⟨0, 0, 1, 0⟩, (mem_unitQuat_iff _).mpr (by simp [Quaternion.normSq_def'])⟩

/-- Jeden znak zmienia wszystkie cztery współrzędne. -/
theorem one_sign_matrix : (cover (negId, 1)).val = -1 := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨q, rfl⟩ := coords.surjective x
  rw [cover_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  change coords ((toQuat negId).val * q * star (toQuat 1).val) = _
  rw [toQuat_negId, map_one]
  change coords ((-1 : ℍ) * q * star 1) = _
  rw [star_one, mul_one, neg_one_mul, map_neg]

/-- Dwie różne osie przenoszą biegun dodatni na ujemną trzecią oś. -/
theorem mixed_pole :
    (cover (toSU2 axisI, toSU2 axisJ)).val *ᵥ ![0, 0, 0, 1] = ![0, 0, -1, 0] := by
  change (cover (toSU2 axisI, toSU2 axisJ)).val *ᵥ coords 1 = _
  rw [cover_mulVec]
  simp only [toQuat_toSU2, mul_one]
  funext i
  fin_cases i <;> simp [coords_apply, axisI, axisJ]

/-- Sprzężenie przez I jest półobrotem w płaszczyźnie drugiej i trzeciej osi. -/
theorem conjugation_half_turn :
    (cover (toSU2 axisI, toSU2 axisI)).val = diagonal ![1, -1, -1, 1] := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨q, rfl⟩ := coords.surjective x
  rw [cover_mulVec]
  simp only [toQuat_toSU2]
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp [coords_apply, axisI]

/-- Pojedynczy fundamentalny czynnik nie schodzi do SO(4). -/
theorem first_factor_does_not_descend :
    ¬ ∃ τ : SO4 →* SU2, τ.comp cover = MonoidHom.fst SU2 SU2 := by
  rintro ⟨τ, h⟩
  have he := DFunLike.congr_fun h minusOne
  change τ (cover minusOne) = negId at he
  rw [cover_minusOne, map_one] at he
  exact negId_ne_one he.symm

/-- Na własnym pokryciu konstrukcja ilorazowa odtwarza identyczność. -/
theorem descend_self : descend cover cover_minusOne = MonoidHom.id SO4 := by
  apply MonoidHom.ext
  intro A
  obtain ⟨g, rfl⟩ := cover_surjective A
  exact descend_cover _ _ _

/-- Czynnik 1/2 w spinie daje −I po pełnym obrocie przestrzennym. -/
theorem spin_full_turn : expSU2 (spinEquiv ![2 * π, 0, 0]) = negId := by
  apply toQuat_val_injective
  change (toQuat (expSU2 (spinEquiv ![2 * π, 0, 0]))).val = (toQuat negId).val
  rw [toQuat_expSU2, toQuat_negId]
  change NormedSpace.exp (spinQuat (spinEquiv ![2 * π, 0, 0])) = -1
  have h : halfVector ![2 * π, 0, 0] = π • axisI.val := by
    ext <;> simp [halfVector, axisI]
  rw [spinQuat_spinEquiv, h, exp_angle axisI.val rfl (unitQuat_norm axisI) π Real.pi_pos.le,
    Real.cos_pi, Real.sin_pi, zero_smul, add_zero, Quaternion.coe_neg, Quaternion.coe_one]

/-- Te same dwa znaki znoszą się w reprezentacji definiującej SO(4). -/
theorem spatial_full_turn : expSO4 (rotationEquiv (![2 * π, 0, 0], 0)) = 1 := by
  rw [← cover_chiralExp, chiralExp, so4Equiv_rotation, add_zero, sub_zero, spin_full_turn]
  exact cover_minusOne

end SeedCore.V5.B6Cover.Tests

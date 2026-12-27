import SeedCore.V5.Hydrogen.B6SpinCoherent
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Reprezentacja grupy SU(2) na pojedynczym spinie k/2 -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin

theorem symPower_one (k : ℕ) : symPower k 1 = 1 := by
  apply coherent_ext_matrix
  intro v
  rw [symPower_coherent, one_mulVec, one_mulVec]

theorem symPower_mul (k : ℕ) (X Y : Spin 1) :
    symPower k (X * Y) = symPower k X * symPower k Y := by
  apply coherent_ext_matrix
  intro v
  rw [symPower_coherent, ← mulVec_mulVec, ← mulVec_mulVec,
    symPower_coherent, symPower_coherent]

theorem symPower_smul (k : ℕ) (z : ℂ) (X : Spin 1) :
    symPower k (z • X) = z ^ k • symPower k X := by
  apply coherent_ext_matrix
  intro v
  rw [symPower_coherent, Matrix.smul_mulVec, coherent_smul, Matrix.smul_mulVec,
    symPower_coherent]

/-- Sprzężenie hermitowskie jest zachowane także poza grupą unitarną. -/
theorem symPower_adjoint (k : ℕ) (X : Spin 1) :
    (symPower k X)ᴴ = symPower k Xᴴ := by
  apply coherent_ext_matrix
  intro v
  apply coherent_ext
  intro u
  rw [dotProduct_mulVec, vecMul_conjTranspose, coherent_star, symPower_coherent,
    coherent_star, symPower_coherent, coherent_dot, coherent_dot, dotProduct_mulVec,
    vecMul_conjTranspose]

theorem symPower_unitary (k : ℕ) {X : Spin 1} (h : X ∈ unitaryGroup (Fin 2) ℂ) :
    symPower k X ∈ unitaryGroup (Fin (k+1)) ℂ := by
  have hx : Xᴴ * X = 1 := h.1
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, symPower_adjoint, ← symPower_mul, hx,
    symPower_one]

theorem symPower_ground (X : Spin 1) : symPower 0 X = 1 := by
  apply coherent_ext_matrix
  intro x
  rw [symPower_coherent, one_mulVec]
  funext r
  simp [coherent]

theorem coherent_one (x : Fin 2 → ℂ) : coherent 1 x = x := by
  funext r
  fin_cases r <;> norm_num [coherent, binomNorm]

/-- Ta sama baza co w reprezentacji definiującej, bez zmiany znaku drugiej osi. -/
theorem symPower_fundamental (X : Spin 1) : symPower 1 X = X := by
  apply coherent_ext_matrix
  intro v
  rw [symPower_coherent, coherent_one, coherent_one]

/-- Grupa macierzy unitarnych o wyznaczniku jeden w wymiarze dwa. -/
abbrev SU2 := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- Nietrywialny element centralny SU(2). -/
def centralNeg : SU2 :=
  ⟨-(1 : Spin 1), by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', det_neg]
    norm_num⟩

theorem centralNeg_val : centralNeg.val = -(1 : Spin 1) := rfl

theorem centralNeg_mul (g : SU2) : (centralNeg * g).val = -g.val := by
  change -(1 : Spin 1) * g.val = _
  rw [neg_mul, one_mul]

theorem centralNeg_commute (g : SU2) : Commute centralNeg g := by
  change centralNeg * g = g * centralNeg
  apply Subtype.ext
  rw [centralNeg_mul]
  change -g.val = g.val * -(1 : Spin 1)
  rw [mul_neg, mul_one]

theorem centralNeg_sq : centralNeg ^ 2 = 1 := by
  rw [sq]
  apply Subtype.ext
  rw [centralNeg_mul, centralNeg_val, neg_neg]
  rfl

/-- Reprezentacja macierzowa pojedynczego spinu. -/
def spinRep (k : ℕ) : SU2 →* ↥(unitaryGroup (Fin (k+1)) ℂ) where
  toFun g := ⟨symPower k g.val, symPower_unitary k g.property.1⟩
  map_one' := Subtype.ext (symPower_one k)
  map_mul' g h := Subtype.ext (symPower_mul k g.val h.val)

theorem spinRep_val (k : ℕ) (g : SU2) : (spinRep k g).val = symPower k g.val := rfl

theorem continuous_spinRep (k : ℕ) : Continuous (spinRep k) :=
  ((continuous_symPower k).comp continuous_subtypeVal).subtype_mk _

theorem spinRep_ground (g : SU2) : spinRep 0 g = 1 :=
  Subtype.ext (symPower_ground g.val)

theorem spinRep_fundamental (g : SU2) : (spinRep 1 g).val = g.val :=
  symPower_fundamental g.val

theorem spinRep_center (k : ℕ) :
    (spinRep k centralNeg).val = (-1 : ℂ)^k • (1 : Spin k) := by
  rw [spinRep_val, centralNeg_val, ← neg_one_smul ℂ (1 : Spin 1), symPower_smul, symPower_one]

end SeedCore.V5.B6Spin
end

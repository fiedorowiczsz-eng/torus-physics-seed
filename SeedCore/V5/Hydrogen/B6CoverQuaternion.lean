import SeedCore.V5.Hydrogen.B6CoverTypes

/-!
# Kwaterniony jednostkowe a macierzowa SU(2)

Wektorowi (x,y,z) odpowiada −i(xσ₁ + yσ₂ + zσ₃). Dzięki temu trzy jednostki
urojone mają prawoskrętną orientację, a w generatorach spinu pozostaje czynnik 1/2.
Odwzorowanie odwrotne odczytuje pierwszy wiersz. Drugi wiersz odtwarza się
z równości sprzężenia hermitowskiego i macierzy dołączonej.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open scoped Quaternion

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev UnitQuat : Type := ↥(unitary ℍ)

/-- Rzeczywista postać liniowa włożenia ℍ w M₂(ℂ). -/
def quatLinear : ℍ →ₗ[ℝ] Mat2 where
  toFun q :=
    !![⟨q.re, -q.imK⟩, ⟨-q.imJ, -q.imI⟩;
       ⟨q.imJ, -q.imI⟩, ⟨q.re, q.imK⟩]
  map_add' p q := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [add_comm]
  map_smul' c q := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.smul_apply]

/-- Włożenie algebr rzeczywistych, z mnożeniem kwaternionowym po lewej. -/
def quatMatrix : ℍ →ₐ[ℝ] Mat2 :=
  AlgHom.ofLinearMap quatLinear
    (by
      ext i j : 2
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [quatLinear])
    (by
      intro p q
      ext i j : 2
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [quatLinear, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

theorem quatMatrix_apply (q : ℍ) :
    quatMatrix q =
      !![⟨q.re, -q.imK⟩, ⟨-q.imJ, -q.imI⟩;
         ⟨q.imJ, -q.imI⟩, ⟨q.re, q.imK⟩] := rfl

/-- Odczyt współrzędnych z dwóch liczb zespolonych w pierwszym wierszu. -/
def matrixQuat : Mat2 →ₗ[ℝ] ℍ where
  toFun A := ⟨(A 0 0).re, -(A 0 1).im, -(A 0 1).re, -(A 0 0).im⟩
  map_add' A B := by ext <;> simp [add_comm]
  map_smul' c A := by ext <;> simp [Matrix.smul_apply]

@[simp] theorem matrixQuat_quatMatrix (q : ℍ) : matrixQuat (quatMatrix q) = q := by
  ext <;> simp [matrixQuat, quatMatrix_apply]

theorem quatMatrix_injective : Function.Injective quatMatrix :=
  Function.LeftInverse.injective matrixQuat_quatMatrix

theorem quatMatrix_star (q : ℍ) : quatMatrix (star q) = star (quatMatrix q) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMatrix_apply]

theorem det_quatMatrix (q : ℍ) : (quatMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [quatMatrix_apply, Matrix.det_fin_two, Quaternion.normSq_def', sq] <;> ring

theorem su2_adjugate (A : SU2) : star A.val = A.val.adjugate := by
  have ha : A.val * A.val.adjugate = 1 := by
    rw [Matrix.mul_adjugate, (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2, one_smul]
  exact left_inv_eq_right_inv A.property.1.1 ha

theorem quatMatrix_matrixQuat (A : SU2) : quatMatrix (matrixQuat A.val) = A.val := by
  have h := su2_adjugate A
  rw [Matrix.adjugate_fin_two] at h
  have h₀ : star (A.val 0 0) = A.val 1 1 := congrFun (congrFun h 0) 0
  have h₁ : star (A.val 0 1) = -A.val 1 0 := congrFun (congrFun h 1) 0
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMatrix_apply, matrixQuat, ← h₀, ← neg_eq_iff_eq_neg.mpr h₁]

theorem mem_unitQuat_iff (q : ℍ) : q ∈ unitary ℍ ↔ Quaternion.normSq q = 1 := by
  constructor
  · intro h
    exact congrArg QuaternionAlgebra.re h.2
  · intro h
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h,
      Quaternion.coe_one, and_self]

theorem unitQuat_normSq (u : UnitQuat) : Quaternion.normSq u.val = 1 :=
  (mem_unitQuat_iff _).mp u.property

theorem unitQuat_norm (u : UnitQuat) : ‖u.val‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, unitQuat_normSq, Real.sqrt_one]

theorem mem_unitQuat_iff_norm (q : ℍ) : q ∈ unitary ℍ ↔ ‖q‖ = 1 :=
  ⟨fun h => unitQuat_norm ⟨q, h⟩, fun h => (mem_unitQuat_iff _).mpr (by
    rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul])⟩

theorem quatMatrix_mem (u : UnitQuat) :
    quatMatrix u.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, ← quatMatrix_star,
    ← map_mul, u.property.2, map_one, det_quatMatrix, unitQuat_normSq, Complex.ofReal_one]
  exact ⟨rfl, rfl⟩

theorem matrixQuat_mem (A : SU2) : matrixQuat A.val ∈ unitary ℍ := by
  rw [mem_unitQuat_iff]
  apply Complex.ofReal_injective
  rw [← det_quatMatrix, quatMatrix_matrixQuat, Complex.ofReal_one]
  exact (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2

/-- Izomorfizm grupy kwaternionów jednostkowych na całą macierzową SU(2). -/
def toSU2 : UnitQuat ≃* SU2 where
  toFun u := ⟨quatMatrix u.val, quatMatrix_mem u⟩
  invFun A := ⟨matrixQuat A.val, matrixQuat_mem A⟩
  left_inv u := Subtype.ext (matrixQuat_quatMatrix u.val)
  right_inv A := Subtype.ext (quatMatrix_matrixQuat A)
  map_mul' u v := Subtype.ext (map_mul quatMatrix u.val v.val)

def toQuat : SU2 ≃* UnitQuat := toSU2.symm

theorem toSU2_val (u : UnitQuat) : (toSU2 u).val = quatMatrix u.val := rfl
theorem toQuat_val (A : SU2) : (toQuat A).val = matrixQuat A.val := rfl

@[simp] theorem toQuat_toSU2 (u : UnitQuat) : toQuat (toSU2 u) = u :=
  toSU2.symm_apply_apply u

@[simp] theorem toSU2_toQuat (A : SU2) : toSU2 (toQuat A) = A :=
  toSU2.apply_symm_apply A

@[simp] theorem toQuat_negId : (toQuat negId).val = -1 := by
  apply quatMatrix_injective
  rw [toQuat_val, quatMatrix_matrixQuat, negId_val, map_neg, map_one]

theorem continuous_toSU2 : Continuous toSU2 :=
  (quatLinear.continuous_of_finiteDimensional.comp continuous_subtypeVal).subtype_mk _

theorem continuous_toQuat : Continuous toQuat :=
  (matrixQuat.continuous_of_finiteDimensional.comp continuous_subtypeVal).subtype_mk _

end SeedCore.V5.B6Cover

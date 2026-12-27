import SeedCore.V5.Hydrogen.B6CoverTypes

/-!
# Współrzędne obrotów

Kolejność (I, J, K, 1) zgadza się z kolejnością osi sfery Focka.
Przejście z izometrii kwaternionów do macierzy zachowuje wyznacznik.
Każdy element macierzowej SO(4) ma tu reprezentanta izometrycznego.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open Matrix
open scoped Quaternion RealInnerProductSpace

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev QIso := ℍ ≃ₗᵢ[ℝ] ℍ

/-- Kolumna rzeczywista. Część skalarna kwaternionu jest ostatnia. -/
def coords : ℍ ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun q := ![q.imI, q.imJ, q.imK, q.re]
  invFun x := ⟨x 3, x 0, x 1, x 2⟩
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' c q := by funext i; fin_cases i <;> rfl

theorem coords_apply (q : ℍ) : coords q = ![q.imI, q.imJ, q.imK, q.re] := rfl
theorem coords_symm_apply (x : Fin 4 → ℝ) :
    coords.symm x = (⟨x 3, x 0, x 1, x 2⟩ : ℍ) := rfl

theorem dot_coords (p q : ℍ) : coords p ⬝ᵥ coords q = ⟪p, q⟫ := by
  simp [coords_apply, dotProduct, Fin.sum_univ_four, Quaternion.inner_def]
  ring

/-- Izometria w zwykłej normie euklidesowej na czterech współrzędnych. -/
def coordIsometry : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (coords.trans (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm).isometryOfInner (by
    intro p q
    change ⟪WithLp.toLp 2 (coords p), WithLp.toLp 2 (coords q)⟫ = _
    rw [← dot_coords, PiLp.inner_apply]
    simp [dotProduct, RCLike.inner_apply, mul_comm])

def coordBasis : OrthonormalBasis (Fin 4) ℝ ℍ := .ofRepr coordIsometry

theorem coordBasis_repr (q : ℍ) : ⇑(coordBasis.toBasis.repr q) = coords q := by
  funext i
  exact coordBasis.coe_toBasis_repr_apply q i

/-- Macierz dowolnego endomorfizmu rzeczywistego kwaternionów. -/
def matrixOf : (ℍ →ₗ[ℝ] ℍ) ≃ₐ[ℝ] Mat4 :=
  LinearMap.toMatrixAlgEquiv coordBasis.toBasis

theorem matrixOf_apply (T : ℍ →ₗ[ℝ] ℍ) (i j : Fin 4) :
    matrixOf T i j = coords (T (coordBasis j)) i := by
  rw [matrixOf, LinearMap.toMatrixAlgEquiv_apply, coordBasis_repr, OrthonormalBasis.coe_toBasis]

theorem matrixOf_mulVec (T : ℍ →ₗ[ℝ] ℍ) (q : ℍ) :
    matrixOf T *ᵥ coords q = coords (T q) := by
  rw [← coordBasis_repr, ← coordBasis_repr]
  exact LinearMap.toMatrix_mulVec_repr _ _ T q

theorem det_matrixOf (T : ℍ →ₗ[ℝ] ℍ) : (matrixOf T).det = LinearMap.det T :=
  LinearMap.det_toMatrix coordBasis.toBasis T

theorem matrixOf_orthogonal (T : QIso) :
    matrixOf T.toLinearMap ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
  T.toMatrix_mem_unitaryGroup coordBasis coordBasis

theorem so4_dot (A : SO4) (x y : Fin 4 → ℝ) :
    (A.val *ᵥ x) ⬝ᵥ (A.val *ᵥ y) = x ⬝ᵥ y := by
  have ha := (Matrix.mem_orthogonalGroup_iff' _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  rw [← Matrix.dotProduct_transpose_mulVec A.val y (A.val *ᵥ x),
    Matrix.mulVec_mulVec, ha, Matrix.one_mulVec, dotProduct_comm]

/-- Izometria odpowiadająca dowolnej macierzy SO(4). -/
def ofRotation (A : SO4) : QIso :=
  let U : Matrix.unitaryGroup (Fin 4) ℝ := ⟨A.val, A.property.1⟩
  (coords.trans ((Matrix.UnitaryGroup.toLinearEquiv U).trans coords.symm)).isometryOfInner (by
    intro p q
    change ⟪coords.symm (A.val *ᵥ coords p), coords.symm (A.val *ᵥ coords q)⟫ = _
    rw [← dot_coords, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      so4_dot, dot_coords])

theorem coords_ofRotation (A : SO4) (q : ℍ) :
    coords (ofRotation A q) = A.val *ᵥ coords q :=
  coords.apply_symm_apply _

@[simp] theorem matrixOf_ofRotation (A : SO4) :
    matrixOf (ofRotation A).toLinearMap = A.val := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨q, rfl⟩ := coords.surjective x
  rw [matrixOf_mulVec]
  exact coords_ofRotation A q

theorem det_ofRotation (A : SO4) : LinearMap.det (ofRotation A).toLinearMap = 1 := by
  rw [← det_matrixOf, matrixOf_ofRotation]
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2

end SeedCore.V5.B6Cover

import SeedCore.V5.Hydrogen.B6CoverQuaternion
import SeedCore.V5.Hydrogen.B6CoverCoordinates
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Działanie dwóch kwaternionów

Para (u,v) działa przez q ↦ u q v*. Wyznacznik ma kwadrat 1, jest ciągły
i dla pary neutralnej wynosi 1. Spójność S³ × S³ wyklucza drugą wartość.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open scoped Quaternion Matrix

abbrev QPair := UnitQuat × UnitQuat

theorem unitQuat_sphere : (unitary ℍ : Set ℍ) = Metric.sphere (0 : ℍ) 1 := by
  ext q
  exact (mem_unitQuat_iff_norm q).trans (by rw [Metric.mem_sphere, dist_zero_right])

theorem unitQuat_compact : CompactSpace UnitQuat := by
  apply isCompact_iff_compactSpace.mp
  rw [unitQuat_sphere]
  exact isCompact_sphere _ _

theorem unitQuat_preconnected : PreconnectedSpace UnitQuat := by
  apply isPreconnected_iff_preconnectedSpace.mp
  rw [unitQuat_sphere]
  exact isPreconnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) _ _

/-- Lewo-prawe działanie pary razem z jawnym odwrotnym działaniem. -/
def sandwich (p : QPair) : QIso where
  toFun q := p.1.val * q * star p.2.val
  invFun q := star p.1.val * q * p.2.val
  left_inv q := by
    change star p.1.val * (p.1.val * q * star p.2.val) * p.2.val = q
    rw [← mul_assoc, ← mul_assoc, p.1.property.1, one_mul, mul_assoc,
      p.2.property.1, mul_one]
  right_inv q := by
    change p.1.val * (star p.1.val * q * p.2.val) * star p.2.val = q
    rw [← mul_assoc, ← mul_assoc, p.1.property.2, one_mul, mul_assoc,
      p.2.property.2, mul_one]
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' c q := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
  norm_map' q := by
    change ‖p.1.val * q * star p.2.val‖ = ‖q‖
    rw [norm_mul, norm_mul, Quaternion.norm_star, unitQuat_norm, unitQuat_norm,
      one_mul, mul_one]

theorem sandwich_apply (p : QPair) (q : ℍ) :
    sandwich p q = p.1.val * q * star p.2.val := rfl

@[simp] theorem sandwich_one : sandwich 1 = 1 := by
  apply LinearIsometryEquiv.ext
  intro q
  change (1 : ℍ) * q * star 1 = q
  rw [star_one, one_mul, mul_one]

theorem sandwich_mul (p r : QPair) :
    sandwich (p * r) = sandwich p * sandwich r := by
  apply LinearIsometryEquiv.ext
  intro q
  change p.1.val * r.1.val * q * star (p.2.val * r.2.val) =
    p.1.val * (r.1.val * q * star r.2.val) * star p.2.val
  simp only [star_mul, mul_assoc]

/-- Działanie zapisane na kolumnach rzeczywistych. -/
def pairMatrix : QPair →* Mat4 where
  toFun p := matrixOf (sandwich p).toLinearMap
  map_one' := by
    rw [sandwich_one]
    exact map_one matrixOf
  map_mul' p r := by
    rw [sandwich_mul]
    exact map_mul matrixOf (sandwich p).toLinearMap (sandwich r).toLinearMap

theorem pairMatrix_apply (p : QPair) (i j : Fin 4) :
    pairMatrix p i j = coords (p.1.val * coordBasis j * star p.2.val) i :=
  matrixOf_apply _ i j

theorem continuous_pairMatrix : Continuous pairMatrix := by
  apply continuous_matrix
  intro i j
  simp only [pairMatrix_apply]
  have h₁ : Continuous (fun p : QPair => p.1.val) := continuous_fst.subtypeVal
  have h₂ : Continuous (fun p : QPair => p.2.val) := continuous_snd.subtypeVal
  exact (continuous_apply i).comp (coords.toLinearMap.continuous_of_finiteDimensional.comp
    ((h₁.mul continuous_const).mul h₂.star))

theorem pairMatrix_orthogonal (p : QPair) :
    pairMatrix p ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
  matrixOf_orthogonal (sandwich p)

theorem det_pairMatrix_sq (p : QPair) : (pairMatrix p).det ^ 2 = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp (pairMatrix_orthogonal p)
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, sq] using
    congrArg Matrix.det h

theorem det_pairMatrix (p : QPair) : (pairMatrix p).det = 1 := by
  rcases sq_eq_one_iff.mp (det_pairMatrix_sq p) with h | h
  · exact h
  have : PreconnectedSpace UnitQuat := unitQuat_preconnected
  have h₀ : (0 : ℝ) ∈ Set.Icc (pairMatrix p).det (pairMatrix 1).det := by
    rw [h, map_one, Matrix.det_one]
    exact ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩
  obtain ⟨r, hr⟩ := intermediate_value_univ p 1 continuous_pairMatrix.matrix_det h₀
  have hsq := det_pairMatrix_sq r
  change (pairMatrix r).det = 0 at hr
  rw [hr, zero_pow (by decide : 2 ≠ 0)] at hsq
  exact (zero_ne_one hsq).elim

theorem det_sandwich (p : QPair) : LinearMap.det (sandwich p).toLinearMap = 1 := by
  rw [← det_matrixOf]
  exact det_pairMatrix p

/-- Oba czynniki przechodzą przez ten sam izomorfizm macierzowo-kwaternionowy. -/
def quatPair : Spin4 ≃* QPair := toQuat.prodCongr toQuat

/-- Homomorfizm z pełnej SU(2) × SU(2) do pełnej macierzowej SO(4). -/
def cover : Spin4 →* SO4 where
  toFun g := ⟨pairMatrix (quatPair g), Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨pairMatrix_orthogonal _, det_pairMatrix _⟩⟩
  map_one' := Subtype.ext (by change pairMatrix (quatPair 1) = 1; rw [map_one, map_one])
  map_mul' g h := Subtype.ext (by
    change pairMatrix (quatPair (g * h)) = pairMatrix (quatPair g) * pairMatrix (quatPair h)
    rw [map_mul, map_mul])

theorem cover_val (g : Spin4) :
    (cover g).val = matrixOf (sandwich (quatPair g)).toLinearMap := rfl

theorem cover_mulVec (g : Spin4) (q : ℍ) :
    (cover g).val *ᵥ coords q = coords ((toQuat g.1).val * q * star (toQuat g.2).val) :=
  matrixOf_mulVec (sandwich (quatPair g)).toLinearMap q

theorem continuous_cover : Continuous cover := by
  have h : Continuous quatPair :=
    (continuous_toQuat.comp continuous_fst).prodMk (continuous_toQuat.comp continuous_snd)
  exact (continuous_pairMatrix.comp h).subtype_mk _

end SeedCore.V5.B6Cover

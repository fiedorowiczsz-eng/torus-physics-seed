import SeedCore.V5.Hydrogen.B6Cover
import SeedCore.V5.Hydrogen.B6CoverExp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Zgodność pokrycia z pełnym izomorfizmem algebr Liego SEED

Mnożenie z lewej oraz mnożenie z prawej przez sprzężenie dają dwa
komutujące obrazy algebry ℍ. Ich suma na generatorach jest dokładnie
macierzą `rotation l a`. Dzięki temu eksponenta tej sumy jest iloczynem
eksponent i zgadza się z pokryciem na każdej podgrupie jednoparametrowej.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open SeedCore.L5_SO4Lie
open Matrix
open scoped Quaternion

/-- Antyautomorfizm sprzężenia kompensuje odwrócenie kolejności mnożenia z prawej. -/
def rightStarLinear : ℍ →ₗ[ℝ] Module.End ℝ ℍ where
  toFun v := LinearMap.mulRight ℝ (star v)
  map_add' v w := by
    apply LinearMap.ext
    intro q
    change q * star (v + w) = q * star v + q * star w
    rw [star_add, mul_add]
  map_smul' c v := by
    apply LinearMap.ext
    intro q
    change q * star (c • v) = c • (q * star v)
    rw [Quaternion.star_smul, mul_smul_comm]

def rightStarAlg : ℍ →ₐ[ℝ] Module.End ℝ ℍ :=
  AlgHom.ofLinearMap rightStarLinear
    (by
      apply LinearMap.ext
      intro q
      change q * star 1 = q
      rw [star_one, mul_one])
    (by
      intro u v
      apply LinearMap.ext
      intro q
      change q * star (u * v) = q * star v * star u
      rw [star_mul, mul_assoc])

def leftMatrix : ℍ →ₐ[ℝ] Mat4 := matrixOf.toAlgHom.comp (Algebra.lmul ℝ ℍ)
def rightMatrix : ℍ →ₐ[ℝ] Mat4 := matrixOf.toAlgHom.comp rightStarAlg

theorem leftMatrix_mulVec (u q : ℍ) :
    leftMatrix u *ᵥ coords q = coords (u * q) :=
  matrixOf_mulVec (Algebra.lmul ℝ ℍ u) q

theorem rightMatrix_mulVec (u q : ℍ) :
    rightMatrix u *ᵥ coords q = coords (q * star u) :=
  matrixOf_mulVec (rightStarAlg u) q

theorem left_right_commute (u v : ℍ) : Commute (leftMatrix u) (rightMatrix v) := by
  rw [commute_iff_eq]
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨q, rfl⟩ := coords.surjective x
  rw [← mulVec_mulVec, ← mulVec_mulVec, rightMatrix_mulVec, leftMatrix_mulVec,
    leftMatrix_mulVec, rightMatrix_mulVec, mul_assoc]

theorem pairMatrix_factor (p : QPair) :
    pairMatrix p = leftMatrix p.1.val * rightMatrix p.2.val := by
  change matrixOf (sandwich p).toLinearMap =
    matrixOf (Algebra.lmul ℝ ℍ p.1.val) * matrixOf (rightStarAlg p.2.val)
  rw [← map_mul]
  exact congrArg matrixOf (LinearMap.ext fun q => mul_assoc p.1.val q (star p.2.val))

/-- Sprawdzenie wszystkich współczynników z właściwym znakiem czwartej współrzędnej. -/
theorem rotation_mulVec (l a : V) (q : ℍ) :
    rotation l a *ᵥ coords q =
      coords (halfVector (l + a) * q + q * star (halfVector (l - a))) := by
  funext i
  fin_cases i <;>
    simp [rotation, coords_apply, halfVector, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem chiral_generator (Z : so4) :
    leftMatrix (spinQuat (so4Equiv Z).1) + rightMatrix (spinQuat (so4Equiv Z).2) = Z.val := by
  obtain ⟨⟨l, a⟩, rfl⟩ := rotationEquiv.surjective Z
  rw [so4Equiv_rotation]
  change leftMatrix (spinQuat (spinEquiv (l + a))) +
    rightMatrix (spinQuat (spinEquiv (l - a))) = rotation l a
  rw [spinQuat_spinEquiv, spinQuat_spinEquiv]
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨q, rfl⟩ := coords.surjective x
  rw [add_mulVec, leftMatrix_mulVec, rightMatrix_mulVec, rotation_mulVec, map_add]

theorem quatAction_exp (f : ℍ →ₐ[ℝ] Mat4) (q : ℍ) :
    f (NormedSpace.exp q) = NormedSpace.exp (f q) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional q

/-- Podniesienie eksponenty generatora do pary eksponent czynników chiralnych. -/
def chiralExp (Z : so4) : Spin4 := (expSU2 (so4Equiv Z).1, expSU2 (so4Equiv Z).2)

theorem cover_chiralExp_val (Z : so4) :
    (cover (chiralExp Z)).val = NormedSpace.exp Z.val := by
  change pairMatrix (toQuat (expSU2 (so4Equiv Z).1), toQuat (expSU2 (so4Equiv Z).2)) = _
  rw [toQuat_expSU2, toQuat_expSU2, pairMatrix_factor]
  change leftMatrix (NormedSpace.exp (spinQuat (so4Equiv Z).1)) *
    rightMatrix (NormedSpace.exp (spinQuat (so4Equiv Z).2)) = _
  rw [quatAction_exp, quatAction_exp, ← Matrix.exp_add_of_commute _ _ (left_right_commute _ _),
    chiral_generator]

/-- Eksponenta rzeczywistej macierzy antysymetrycznej jako element macierzowej SO(4). -/
def expSO4 (Z : so4) : SO4 :=
  ⟨NormedSpace.exp Z.val, by rw [← cover_chiralExp_val]; exact (cover (chiralExp Z)).property⟩

@[simp] theorem expSO4_val (Z : so4) : (expSO4 Z).val = NormedSpace.exp Z.val := rfl

theorem cover_chiralExp (Z : so4) : cover (chiralExp Z) = expSO4 Z :=
  Subtype.ext (cover_chiralExp_val Z)

theorem cover_expSU2 (X Y : su2) :
    cover (expSU2 X, expSU2 Y) = expSO4 (so4Equiv.symm (X, Y)) := by
  rw [← cover_chiralExp, chiralExp, LieEquiv.apply_symm_apply]

theorem expSO4_surjective : Function.Surjective expSO4 := by
  intro A
  obtain ⟨⟨U, V'⟩, rfl⟩ := cover_surjective A
  obtain ⟨X, rfl⟩ := expSU2_surjective U
  obtain ⟨Y, rfl⟩ := expSU2_surjective V'
  exact ⟨so4Equiv.symm (X, Y), (cover_expSU2 X Y).symm⟩

theorem descend_expSO4 {M : Type*} [Monoid M] (ρ : Spin4 →* M) (h : ρ minusOne = 1)
    (Z : so4) : descend ρ h (expSO4 Z) =
      ρ (expSU2 (so4Equiv Z).1, expSU2 (so4Equiv Z).2) := by
  rw [← cover_chiralExp, descend_cover]
  rfl

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_cover_chiralExp (Z : so4) :
    HasDerivAt (fun t : ℝ => (cover (chiralExp (t • Z))).val) Z.val 0 := by
  simp only [cover_chiralExp_val]
  change HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Z.val)) Z.val 0
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using!
    hasDerivAt_exp_smul_const Z.val (0 : ℝ)

end SeedCore.V5.B6Cover

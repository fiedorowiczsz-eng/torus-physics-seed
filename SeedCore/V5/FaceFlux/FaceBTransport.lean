import SeedCore.V5.YangMills.B1YMFlux

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Rzeczywista metryka w kolorze to Re Tr(AB)/2. Dla dowodu istnienia ODE
potrzebujemy gładkiego rozszerzenia transportu poza grupę. Projekcja
przez metrykę ma tę zaletę, że nawet tam zachowuje wzór na sprzężenie.
Na grupie projekcja jest identycznością na transportowanym kolorze.
-/

def pairedMap {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (b : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : X →L[ℝ] Y →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

def testColor : Mat2 →L[ℝ] (Color →L[ℝ] ℝ) :=
  pairedMap <| LinearMap.mk₂ ℝ (fun (M : Mat2) (K : Color) => trPair M K.val)
      (fun _ _ _ => trPair_add_left _ _ _) (fun c _ _ => trPair_smul_left _ _ c)
      (fun _ _ _ => trPair_add _ _ _) (fun c _ _ => trPair_smul _ _ c)

def project : Mat2 →L[ℝ] Color := colorDual.symm.toContinuousLinearMap.comp testColor

theorem project_pair (M : Mat2) (K : Color) :
    trPair (project M).val K.val = trPair M K.val := by
  change colorDual (colorDual.symm (testColor M)) K = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem project_id (K : Color) : project K.val = K :=
  color_ext (project_pair K.val)

def carry (U : Mat2) : Color →L[ℝ] Color :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => project (U * K.val * Uᴴ)
      map_add' := by
        intro K L
        rw [Submodule.coe_add,Matrix.mul_add,Matrix.add_mul,map_add]
      map_smul' := by
        intro c K
        rw [Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul]
        rfl }

theorem carry_apply (U : Mat2) (K : Color) : carry U K = project (U * K.val * Uᴴ) := rfl

theorem carry_unitary {U : Mat2} (hu : IsUnitaryMat U) (K : Color) :
    carry U K = adj hu K := project_id (adj hu K)

theorem carry_val {U : Mat2} (hu : IsUnitaryMat U) (K : Color) :
    (carry U K).val = U * K.val * Uᴴ := by rw [carry_unitary hu]; rfl

theorem carry_one (K : Color) : carry 1 K = K := by
  rw [carry_apply,Matrix.one_mul,conjTranspose_one,Matrix.mul_one,project_id]

theorem carry_pair (U : Mat2) (K L : Color) :
    trPair (carry U K).val L.val = trPair K.val (carry Uᴴ L).val := by
  rw [carry_apply,project_pair,trPair_adjoint,carry_apply,conjTranspose_conjTranspose]
  conv_rhs => rw [trPair_comm,project_pair,trPair_comm]

theorem carry_pair_right (U : Mat2) (K L : Color) :
    trPair K.val (carry U L).val = trPair (carry Uᴴ K).val L.val := by
  rw [carry_pair,conjTranspose_conjTranspose]

theorem carry_mul {V : Mat2} (hv : IsUnitaryMat V) (U : Mat2) (K : Color) :
    carry U (carry V K) = carry (U * V) K := by
  rw [carry_apply,carry_val hv,carry_apply,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem carry_mul_left {U : Mat2} (hu : IsUnitaryMat U) (V : Mat2) (K : Color) :
    carry U (carry V K) = carry (U * V) K := by
  apply color_ext
  intro L
  rw [carry_pair,carry_pair,carry_mul (isUnitaryMat_conjTranspose hu),carry_pair,
    conjTranspose_mul]

theorem carry_gauge {G H : Mat2} (hg : IsUnitaryMat G) (hh : IsUnitaryMat H)
    (U : Mat2) (K : Color) :
    carry (G * U * Hᴴ) (adjMap hh K) = adjMap hg (carry U K) := by
  change carry (G * U * Hᴴ) (adj hh K) = adj hg (carry U K)
  rw [← carry_unitary hh,← carry_unitary hg,carry_mul hh,Matrix.mul_assoc _ Hᴴ,
    hh.1,Matrix.mul_one,carry_mul_left hg]

theorem carry_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : X → Mat2} {K : X → Color} (hu : ContDiff ℝ 1 U) (hk : ContDiff ℝ 1 K) :
    ContDiff ℝ 1 (fun s => carry (U s) (K s)) :=
  project.contDiff.comp ((hu.mul (colorSpace.subtypeL.contDiff.comp hk)).mul
    (daggerMap.contDiff.comp hu))

end SeedCore.V5.FaceB

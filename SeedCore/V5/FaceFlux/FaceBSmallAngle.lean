import SeedCore.V5.FaceFlux.FaceBAcceleration
import SeedCore.V5.YangMills.B1YMTilt

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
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
W rodzinie łączy Tilt uzupełniamy każdą ścianę o jej naturalny
logarytm. Nawet przy dowolnie małym kącie poprzeczny pęd elektryczny
prowadzi do niezerowej pochodnej defektu w płaszczyźnie 01.
-/

open SeedCore.V5.B1YM.Tilt

def logColor (θ : ℝ) : Color := (-(θ+θ)) • axisZ

theorem log_fixed (θ φ : ℝ) : carry (zLink φ) (logColor θ) = logColor θ := by
  rw [logColor,map_smul,zLink_eq,axisZ_seed]
  refine congrArg (fun K : Color => (-(θ+θ)) • K) ?_
  apply Subtype.ext
  rw [carry_val (adjoint_unitary (hopf_su2 pole_unit φ))]
  exact ((stabilizer_iff pole_unit _).mpr ⟨φ,rfl⟩).2

theorem log_defect_zero (s : Side) (θ φ : ℝ) : defect s (zLink φ) (logColor θ) = 0 := by
  cases s
  · rw [defect_right,zLink_dagger,log_fixed,sub_self]
  · rw [defect_left,log_fixed,sub_self]

theorem log_bracket_fixed {θ : ℝ} (ht : 0 < θ) {C : Color}
    (h : bracket (logColor θ) C = 0) (φ : ℝ) : carry (zLink φ) C = C := by
  have he : Complex.I • ((logColor θ).val * C.val - C.val * (logColor θ).val) = (0 : Mat2) :=
    congrArg Subtype.val h
  have hc := (smul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  rw [logColor,Submodule.coe_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub] at hc
  have hz : axisZ.val * C.val = C.val * axisZ.val :=
    sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_left (by linarith))
  have hq : zLink φ * C.val = C.val * zLink φ := by
    rw [zLink,turn,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hz]
  apply Subtype.ext
  rw [carry_val (adjoint_unitary (zLink_su2 φ)),hq,Matrix.mul_assoc,(zLink_su2 φ).2.1,
    Matrix.mul_one]

theorem tilted_right (θ : ℝ) :
    rotation .right (zLink (-(θ+θ))) axisX (carry (zLink θ) axisX) =
      axisX - carry (zLink (-θ)) axisX := by
  rw [rotation_right,carry_mul (adjoint_unitary (zLink_su2 θ)),zLink_mul,
    show -(θ+θ)+θ = -θ by ring]

theorem tilted_difference_ne {θ : ℝ} (ht : 0 < θ) (hm : θ+θ < Real.pi) :
    axisX - carry (zLink (-θ)) axisX ≠ 0 := by
  intro he
  have h := congrArg (carry (zLink θ)) (sub_eq_zero.mp he)
  rw [carry_mul (adjoint_unitary (zLink_su2 _)),← zLink_dagger,(zLink_su2 θ).2.1,
    carry_one,carry_unitary (adjoint_unitary (zLink_su2 θ))] at h
  have hs := higgs_torque θ
  rw [h] at hs
  have hz : axisZ ≠ 0 := by
    intro hz
    have hh := congrArg (fun K : Color => K.val 0 0) hz
    norm_num [axisZ] at hh
  have hsin := Real.sin_pos_of_pos_of_lt_pi (add_pos ht ht) hm
  apply smul_ne_zero (show 2 * Real.sin (θ+θ) ≠ 0 by positivity) hz
  rw [← hs]
  apply Subtype.ext
  simp [bracket]

theorem tilted_bracket_ne (s : Side) {θ : ℝ} (ht : 0 < θ) (hm : θ+θ < Real.pi) :
    bracket (logColor θ)
      (rotation s (zLink (-(θ+θ))) axisX (carry (zLink θ) axisX)) ≠ 0 := by
  let P := zLink (-(θ+θ))
  let C := rotation s P axisX (carry (zLink θ) axisX)
  have hp : IsUnitaryMat P := adjoint_unitary (zLink_su2 _)
  intro hb
  have hf (φ : ℝ) : carry (zLink φ) C = C := log_bracket_fixed ht hb φ
  have he : C = axisX - carry (zLink (-θ)) axisX := by
    rw [← tilted_right]
    cases s with
    | right => rfl
    | left =>
      have hw : carry P C = C := hf _
      rw [← hw]
      unfold C
      rw [rotation_change hp,carry_mul (isUnitaryMat_conjTranspose hp),hp.2,carry_one]
  have hn : C ≠ 0 := by rw [he]; exact tilted_difference_ne ht hm
  have hq : trPair C.val C.val = 0 := by
    conv_lhs => lhs; rw [he]
    rw [Submodule.coe_sub,trPair_sub_left,carry_pair,zLink_dagger,neg_neg,hf,sub_self]
  exact (trPair_pos hn).ne' hq

theorem tilted_acceleration_ne (s : Side) {θ : ℝ} (ht : 0 < θ) (hm : θ+θ < Real.pi) :
    faceAcceleration s (zLink (-(θ+θ))) (logColor θ)
      (rotation s (zLink (-(θ+θ))) axisX (carry (zLink θ) axisX)) ≠ 0 :=
  fun h => tilted_bracket_ne s ht hm
    ((faceAcceleration_zero_iff s (adjoint_unitary (zLink_su2 _)) _ _).mp h).2

end SeedCore.V5.FaceB

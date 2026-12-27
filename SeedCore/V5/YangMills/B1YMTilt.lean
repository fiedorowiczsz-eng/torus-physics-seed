import SeedCore.V5.YangMills.B1YMMagnetic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Rodzina łączy o nieprzemiennych kierunkach. Przy U₀ = iσ₁,
U₁ = exp(iθσ₃), U₂ = 1 odpowiedź w kierunku σ₃ wynosi 2 sin(2θ).
Obliczenie obowiązuje też na torusie z jednym wierzchołkiem. -/

namespace Tilt

def axisX : Color := ⟨!![0,1;1,0],
  by ext i j : 2; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
  by simp [Matrix.trace_fin_two]⟩

def axisZ : Color := ⟨!![1,0;0,-1],
  by ext i j : 2; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
  by simp [Matrix.trace_fin_two]⟩

theorem axisX_sq : axisX.val * axisX.val = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [axisX, Matrix.mul_apply, Fin.sum_univ_two]

theorem axisZ_sq : axisZ.val * axisZ.val = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [axisZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem axisZ_seed : axisZ = fromSeed pole := by
  apply Subtype.ext
  change _ = blochHiggs pole
  rw [blochHiggs_explicit]
  simp [axisZ,pole]

theorem group_axis {K : Color} (h : K.val * K.val = 1) :
    IsSU2Mat (Complex.I • K.val) := by
  simpa only [turn,Real.cos_pi_div_two,Real.sin_pi_div_two,Complex.ofReal_zero,
    Complex.ofReal_one,zero_smul,zero_add,one_mul] using
    turn_su2 (L := K.val) K.property h (Real.pi / 2)

theorem axes_anti : axisX.val * axisZ.val = -(axisZ.val * axisX.val) := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [axisX,axisZ,Matrix.mul_apply,Fin.sum_univ_two]

def xLink : Mat2 := Complex.I • axisX.val

def zLink (θ : ℝ) : Mat2 := turn axisZ.val θ

theorem xLink_su2 : IsSU2Mat xLink := group_axis axisX_sq

theorem zLink_su2 (θ : ℝ) : IsSU2Mat (zLink θ) := turn_su2 axisZ.property axisZ_sq θ

theorem zLink_eq (θ : ℝ) : zLink θ = hopfRot θ pole := by
  rw [zLink,axisZ_seed]
  exact turn_hopf pole_unit _

theorem zLink_mul (θ φ : ℝ) : zLink θ * zLink φ = zLink (θ + φ) := by
  rw [zLink_eq,zLink_eq,zLink_eq,hopf_add pole_unit]

theorem zLink_dagger (θ : ℝ) : (zLink θ)ᴴ = zLink (-θ) := by
  rw [zLink_eq,zLink_eq,hopf_adj pole_unit]

theorem axisX_flip (θ : ℝ) : axisX.val * zLink θ = zLink (-θ) * axisX.val := by
  simp only [zLink,turn,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Matrix.mul_add,
    Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,axes_anti]
  rw [neg_mul,neg_smul,smul_neg]

theorem xLink_flip (θ : ℝ) : xLink * zLink θ = zLink (-θ) * xLink := by
  rw [xLink,Matrix.smul_mul,Matrix.mul_smul,axisX_flip]

theorem xLink_dagger_flip (θ : ℝ) : xLinkᴴ * zLink (-θ) = zLink θ * xLinkᴴ := by
  have h := congrArg (fun M => xLinkᴴ * M * xLinkᴴ) (xLink_flip θ).symm
  rw [Matrix.mul_assoc xLinkᴴ (zLink (-θ) * xLink),Matrix.mul_assoc (zLink (-θ)),
    xLink_su2.2.1,Matrix.mul_one,← Matrix.mul_assoc xLinkᴴ xLink,xLink_su2.1,Matrix.one_mul] at h
  exact h

theorem loop_zLink (θ : ℝ) : loopPair (zLink θ) axisZ = Real.sin θ := by
  unfold loopPair zLink turn
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,axisZ_sq,
    trace_add,trace_smul,trace_smul,traceless,smul_zero,zero_add]
  norm_num [Matrix.trace_fin_two,Complex.mul_im]
  rw [← Complex.ofReal_sin,Complex.ofReal_re]

theorem zLink_adjoint (θ : ℝ) :
    (adj (adjoint_unitary (zLink_su2 θ)) axisX).val = zLink (θ+θ) * axisX.val := by
  change zLink θ * axisX.val * (zLink θ)ᴴ = _
  rw [zLink_dagger,Matrix.mul_assoc,axisX_flip,neg_neg,← Matrix.mul_assoc,zLink_mul]

theorem zLink_difference (θ : ℝ) :
    Complex.I • (zLink (-θ) - zLink θ) = (2 * Real.sin θ) • axisZ.val := by
  rw [zLink,zLink,turn,turn,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
    add_sub_add_left_eq_sub,← sub_smul,smul_smul,← Complex.coe_smul (2 * Real.sin θ)]
  refine congrArg (fun a : ℂ => a • axisZ.val) ?_
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination -(2 * (Real.sin θ : ℂ)) * Complex.I_sq

theorem higgs_torque (θ : ℝ) :
    bracket axisX (adj (adjoint_unitary (zLink_su2 θ)) axisX) =
      (2 * Real.sin (θ+θ)) • axisZ := by
  apply Subtype.ext
  change Complex.I • (axisX.val * (adj (adjoint_unitary (zLink_su2 θ)) axisX).val -
    (adj (adjoint_unitary (zLink_su2 θ)) axisX).val * axisX.val) =
      (2 * Real.sin (θ+θ)) • axisZ.val
  rw [zLink_adjoint,← Matrix.mul_assoc,axisX_flip,Matrix.mul_assoc,
    axisX_sq,Matrix.mul_one,Matrix.mul_assoc,axisX_sq,Matrix.mul_one,zLink_difference]

def links (n : Fin 3 → ℕ) (θ : ℝ) : Links n :=
  fun a _ => if a = 0 then xLink else if a = 1 then zLink θ else 1

theorem links_su2 (n : Fin 3 → ℕ) (θ : ℝ) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (links n θ a x) := by
  unfold links
  split
  · exact xLink_su2
  split
  · exact zLink_su2 θ
  · simp [IsSU2Mat]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem loop01 (θ : ℝ) (x : Sites n) :
    plaquette (links n θ) 0 1 x = zLink (-(θ+θ)) := by
  change xLink * zLink θ * xLinkᴴ * (zLink θ)ᴴ = _
  rw [xLink_flip, Matrix.mul_assoc (zLink (-θ)),xLink_su2.2.1,Matrix.mul_one,
    zLink_dagger,zLink_mul,neg_add]

theorem second01 (θ : ℝ) (x : Sites n) :
    secondCorner (links n θ) 0 1 x = zLink (θ+θ) := by
  change zLink θ * xLinkᴴ * (zLink θ)ᴴ * xLink = _
  rw [zLink_dagger,Matrix.mul_assoc (zLink θ),xLink_dagger_flip,
    ← Matrix.mul_assoc,Matrix.mul_assoc (zLink θ * zLink θ),xLink_su2.1,
    Matrix.mul_one,zLink_mul]

theorem loop12 (θ : ℝ) (x : Sites n) : plaquette (links n θ) 1 2 x = 1 := by
  change zLink θ * 1 * (zLink θ)ᴴ * (1 : Mat2)ᴴ = 1
  rw [Matrix.mul_one,(zLink_su2 θ).2.1,conjTranspose_one,Matrix.one_mul]

theorem third12 (θ : ℝ) (x : Sites n) : thirdCorner (links n θ) 1 2 x = 1 := by
  change (1 : Mat2)ᴴ * (zLink θ * 1 * (zLink θ)ᴴ) = 1
  rw [Matrix.mul_one,(zLink_su2 θ).2.1,conjTranspose_one,Matrix.one_mul]

theorem magnetic (θ : ℝ) (x : Sites n) :
    magneticForce (links n θ) 1 x axisZ = 2 * Real.sin (θ+θ) := by
  rw [magneticForce,Fin.sum_univ_three]
  change planeAt (links n θ) 0 1 x 0 axisZ + planeAt (links n θ) 1 2 x axisZ 0 +
    planeAt (links n θ) 2 0 x 0 0 = _
  rw [planeAt_zero]
  simp only [planeAt,loop01,second01,loop12,third12,loopPair_zero,loopPair_one,
    loop_zLink,Real.sin_neg]
  ring

theorem magnetic_quarter (x : Sites n) :
    magneticForce (links n (Real.pi/4)) 1 x axisZ = 2 := by
  rw [magnetic,show Real.pi/4 + Real.pi/4 = Real.pi/2 by ring,Real.sin_pi_div_two,mul_one]

end Tilt

end SeedCore.V5.B1YM

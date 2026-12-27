import SeedCore.V5.FaceFlux.FaceBStartup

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
Dwa niekomutujące kolory względem odpowiadających im holonomii mogą
dawać zerową sumę źródła w każdym węźle. W następnej części pokażemy,
że w tych danych znika również cała siła działająca na każde łącze.
-/

open SeedCore.V5.B1YM.Tilt

def doubleLinks (n : Fin 3 → ℕ) : Links n :=
  fun a _ => if a = 1 then xLink else quarter

def twoFaces (n : Fin 3 → ℕ) : Faces n :=
  fun a _ => if a = 0 then turned else if a = 1 then -turned else 0

variable {n : Fin 3 → ℕ}

theorem doubleLinks_su2 (a : Fin 3) (x : Sites n) : IsSU2Mat (doubleLinks n a x) := by
  rw [doubleLinks]
  split
  · exact xLink_su2
  · exact zLink_su2 _

theorem turned_ne : turned ≠ 0 := by
  intro h
  have hh : carry quarterᴴ turned = axisX := by
    rw [turned,carry_mul quarter_unitary,quarter_unitary.1,carry_one]
  rw [h,map_zero] at hh
  exact badLoop_nonzero .right (by rw [← hh,defect_zero])

theorem turned_defect_ne (s : Side) : defect s badLoop turned ≠ 0 := by
  have hn := smul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) turned_ne
  rw [two_smul] at hn
  cases s
  · rw [defect_right,turned_flip.2,sub_neg_eq_add]
    exact hn
  · rw [defect_left,turned_flip.1]
    intro he
    exact hn ((sub_neg_eq_add turned turned).symm.trans
      (sub_eq_zero.mpr (sub_eq_zero.mp he).symm))

theorem badLoop_reverse (s : Side) : defect s badLoopᴴ turned = defect s badLoop turned := by
  cases s
  · rw [defect_right,defect_right,conjTranspose_conjTranspose,turned_flip.1,turned_flip.2]
  · rw [defect_left,defect_left,turned_flip.1,turned_flip.2]

theorem xLink_turned : carry xLinkᴴ turned = -turned := by
  have hx : carry xLinkᴴ axisX = axisX := by
    apply Subtype.ext
    have hc : axisX.val * xLink = xLink * axisX.val := by
      rw [xLink,Matrix.mul_smul,Matrix.smul_mul]
    rw [carry_val (isUnitaryMat_conjTranspose (adjoint_unitary xLink_su2)),
      conjTranspose_conjTranspose,Matrix.mul_assoc,hc,cancel_dagger (adjoint_unitary xLink_su2)]
  have he : xLinkᴴ * quarter = quarterᴴ * xLinkᴴ := by
    rw [quarter,zLink_dagger]
    exact (by simpa only [neg_neg] using xLink_dagger_flip (-(Real.pi/4)))
  have ht : carry quarterᴴ axisX = -turned := by
    have hh : carry quarter turned = -axisX := by
      rw [turned,carry_mul quarter_unitary,quarter_sq,badLoop_flip.2]
    have h := congrArg (carry quarterᴴ) hh
    rw [carry_mul quarter_unitary,quarter_unitary.1,carry_one,map_neg] at h
    rw [h,neg_neg]
  rw [turned,carry_mul quarter_unitary,he,
    ← carry_mul (isUnitaryMat_conjTranspose (adjoint_unitary xLink_su2)),hx]
  exact ht

variable [∀ a, NeZero (n a)]

theorem doubleLoops (x : Sites n) :
    plaquette (doubleLinks n) 0 1 x = badLoopᴴ ∧ plaquette (doubleLinks n) 1 2 x = badLoop := by
  have he : plaquette (doubleLinks n) 1 2 x = badLoop := datum_loop x
  refine ⟨?_,he⟩
  rw [← he,plaquette,plaquette]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rfl

theorem exact_cancellation (s : Side) (x : Sites n) :
    defect s (plaquette (doubleLinks n) 0 1 x) (twoFaces n 0 x) ≠ 0 ∧
    defect s (plaquette (doubleLinks n) 1 2 x) (twoFaces n 1 x) ≠ 0 ∧
    source s (doubleLinks n) (twoFaces n) x = 0 := by
  obtain ⟨h0,h1⟩ := doubleLoops x
  constructor
  · rw [h0]
    change defect s badLoopᴴ turned ≠ 0
    rw [badLoop_reverse]
    exact turned_defect_ne s
  constructor
  · rw [h1]
    change defect s badLoop (-turned) ≠ 0
    rw [defect_neg,neg_ne_zero]
    exact turned_defect_ne s
  · rw [source,Fin.sum_univ_three]
    change defect s (plaquette (doubleLinks n) 0 1 x) turned +
      defect s (plaquette (doubleLinks n) 1 2 x) (-turned) +
      defect s (plaquette (doubleLinks n) 2 0 x) 0 = 0
    rw [h0,h1,defect_neg,badLoop_reverse,defect_zero,add_neg_cancel,add_zero]

end SeedCore.V5.FaceB

import SeedCore.V5.FaceFlux.FaceBSmallAngle
import SeedCore.V5.FaceFlux.FaceBFrames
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
Dokładna zgodność P(0) = exp(iB(0)) i zerowy Gauss nie wystarczają.
Dane leżą na głównej gałęzi kąta od −π do π. Dowód działa na każdym
torusie i przy wszystkich dopuszczalnych sprzężeniach, dla obu wariantów.
-/

open SeedCore.V5.B1YM.Tilt
open Set

def initialAngle (θ : ℝ) (a : Fin 3) : ℝ := if a = 0 then -(θ+θ) else 0

def compatible (n : Fin 3 → ℕ) (θ : ℝ) : Extended n :=
  (((links n θ,0,0),startingE n,0),fun a _ => initialAngle θ a • axisZ)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem compatible_axis (θ : ℝ) (a : Fin 3) (x : Sites n) :
    (compatible n θ).2 a x = initialAngle θ a • axisZ ∧
    plaquette (compatible n θ).1.1.1 a (a+1) x = zLink (initialAngle θ a) := by
  refine ⟨rfl,?_⟩
  change plaquette (links n θ) a (a+1) x = _
  fin_cases a
  · exact loop01 θ x
  · change plaquette (links n θ) 1 2 x = zLink 0
    rw [loop12,zLink,turn_zero]
  · change 1 * xLink * (1 : Mat2)ᴴ * xLinkᴴ = zLink 0
    rw [Matrix.one_mul,conjTranspose_one,Matrix.mul_one,xLink_su2.2.1,zLink,turn_zero]

theorem compatible_law (θ : ℝ) : GaussLaw (compatible n θ).1 := tilted_law θ

theorem compatible_flat (θ : ℝ) (x : Sites n) (a : Fin 3) (ha : a ≠ 0) :
    plaquette (compatible n θ).1.1.1 a (a+1) x = 1 ∧ (compatible n θ).2 a x = 0 := by
  rw [(compatible_axis θ a x).1,(compatible_axis θ a x).2,initialAngle,ite_eq_right ha,zLink,turn_zero]
  exact ⟨rfl,zero_smul _ _⟩

theorem compatible_source (s : Side) (θ : ℝ) (x : Sites n) :
    source s (compatible n θ).1.1.1 (compatible n θ).2 x = 0 := by
  rw [source_single s _ _ x 0 (fun a ha => (compatible_flat θ x a ha).2),
    (compatible_axis θ 0 x).2]
  exact log_defect_zero s θ _

theorem compatible_rotation (s : Side) (θ : ℝ) (x : Sites n) :
    curl s (compatible n θ).1.1.1 (compatible n θ).1.2.1 0 x =
      rotation s (zLink (-(θ+θ))) axisX (carry (zLink θ) axisX) := by
  have ha : arm (links n θ) (startingE n) 0 1 x = axisX := by simp [arm,startingE]
  have hb : arm (links n θ) (startingE n) 1 0 x = carry (zLink θ) axisX := by
    simp [arm,startingE,links]
  change faceCurl s (links n θ) (startingE n) 0 1 x = _
  rw [faceCurl,ha,hb,loop01]

theorem compatible_frames {θ : ℝ} (ht : 0 < θ) (hm : θ+θ < Real.pi)
    {c : Couplings} {z : ℝ → Extended n} (hd : Solves .right c z) (hz : z 0 = compatible n θ) :
    ¬ Solves .left c (fun t => reframeState (z t)) := by
  have hp : Physical (z 0).1 := by rw [hz]; exact links_su2 n _
  intro h
  have he := (hd.reframe_iff hp).mp h 0 0 0
  rw [hz,compatible_rotation] at he
  exact tilted_bracket_ne .right ht hm he

theorem compatible_acceleration (s : Side) {θ : ℝ} (ht : 0 < θ) (hm : θ+θ < Real.pi)
    (x : Sites n) :
    gaussAcceleration s (compatible n θ).1.1.1 (compatible n θ).2 (compatible n θ).1.2.1 x ≠ 0 := by
  rw [gaussAcceleration_single s _ _ _ 0 x (compatible_flat θ x),
    (compatible_axis θ 0 x).2,compatible_rotation]
  exact tilted_acceleration_ne s ht hm

theorem compatible_counterexample (s : Side) (c : Couplings) {θ : ℝ}
    (ht : 0 < θ) (hm : θ+θ < Real.pi) :
    ∃ z : ℝ → Extended n, z 0 = compatible n θ ∧ Equations s c z ∧ GaussLaw (z 0).1 ∧
      (∀ a x, (z 0).2 a x = initialAngle θ a • axisZ ∧
        plaquette (z 0).1.1.1 a (a+1) x = zLink (initialAngle θ a)) ∧
      ∀ x, deriv (fun v => gauss (z v).1 x) 0 = 0 ∧
        deriv (deriv (fun v => gauss (z v).1 x)) 0 ≠ 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) ε, gauss (z t).1 x ≠ 0 := by
  have hp : Physical (compatible n θ).1 := links_su2 n _
  obtain ⟨z,⟨hz,hd⟩,_⟩ := global_Cauchy s c (compatible n θ) hp
  have hu : Physical (z 0).1 := by rw [hz]; exact hp
  refine ⟨z,hz,(equations_iff s c z).mpr hd,by rw [hz]; exact compatible_law _,
    by rw [hz]; exact compatible_axis θ,fun x => ?_⟩
  have hf : deriv (fun v => gauss (z v).1 x) 0 = 0 := by
    rw [hd.gauss_deriv hu,hz,compatible_source,Submodule.coe_zero]
  have he := hd.gauss_acceleration hu 0 x
  have hn : (gaussAcceleration s (z 0).1.1.1 (z 0).2 (z 0).1.2.1 x).val ≠ 0 := by
    rw [hz]
    exact fun h => compatible_acceleration s ht hm x (Subtype.ext h)
  exact ⟨hf,fun h => hn (he.deriv.symm.trans h),leave_second he hn hf⟩

end SeedCore.V5.FaceB

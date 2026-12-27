import SeedCore.V5.FaceFlux.FaceBTransport
import SeedCore.V5.FaceFlux.FaceBCurl
import SeedCore.V5.FaceFlux.FaceBAdjoint
import SeedCore.V5.FaceFlux.FaceBGauge
import SeedCore.V5.FaceFlux.FaceBRegular
import SeedCore.V5.FaceFlux.FaceBDefect
import SeedCore.V5.FaceFlux.FaceBWard
import SeedCore.V5.FaceFlux.FaceBModel
import SeedCore.V5.FaceFlux.FaceBLocal
import SeedCore.V5.FaceFlux.FaceBEnergy
import SeedCore.V5.FaceFlux.FaceBFlow
import SeedCore.V5.FaceFlux.FaceBGauss
import SeedCore.V5.FaceFlux.FaceBNoether
import SeedCore.V5.FaceFlux.FaceBWitness
import SeedCore.V5.FaceFlux.FaceBCentre
import SeedCore.V5.FaceFlux.FaceBSurjective
import SeedCore.V5.FaceFlux.FaceBCorrection
import SeedCore.V5.FaceFlux.FaceBSecond
import SeedCore.V5.FaceFlux.FaceBStartup
import SeedCore.V5.FaceFlux.FaceBCancellation
import SeedCore.V5.FaceFlux.FaceBStationary
import SeedCore.V5.FaceFlux.FaceBAcceleration
import SeedCore.V5.FaceFlux.FaceBCurvature
import SeedCore.V5.FaceFlux.FaceBFrames
import SeedCore.V5.FaceFlux.FaceBSmallAngle
import SeedCore.V5.FaceFlux.FaceBCompatible
import SeedCore.V5.FaceFlux.FaceBAxis
import SeedCore.V5.FaceFlux.FaceBMaxwell
import SeedCore.V5.FaceFlux.FaceBAxisForces
import SeedCore.V5.FaceFlux.FaceBReduction
import SeedCore.V5.FaceFlux.FaceBAxisFlow
import SeedCore.V5.FaceFlux.FaceBProjection
import SeedCore.V5.FaceFlux.FaceBAxisLaw
import SeedCore.V5.FaceFlux.FaceBLarge
import SeedCore.V5.FaceFlux.FaceBResult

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
Testy orientacji, okresów zdegenerowanych i dużego pola. W pierwszym
teście wyznaczamy wartość siły wprost z czterech lokalnych składników,
nie korzystając z tożsamości Gaussa.
-/

open SeedCore.V5
open SeedCore.V5.B1YM.Tilt
open Filter
open scoped Topology

namespace Tests

abbrev tiny : Fin 3 → ℕ := fun _ => 1
abbrev box : Fin 3 → ℕ := fun _ => 2

def uniformFace (n : Fin 3 → ℕ) : Faces n := fun a _ => if a = 0 then axisX else 0

theorem single_site_force (x : Sites tiny) :
    curlAdj .right (links tiny (Real.pi/4)) (uniformFace tiny) 1 x = axisX + axisX := by
  let U := links tiny (Real.pi/4)
  let B := uniformFace tiny
  have ha (y : Sites tiny) : pull (firstFrame .right) U B 0 y = axisX := by
    simp [pull,firstFrame,carry_one,B,uniformFace]
  have hb (y : Sites tiny) : pull (secondFrame .right) U B 0 y = -axisX := by
    have he : plaquette U 0 1 y = badLoop := datum_loop y
    change carry (plaquette U 0 1 y)ᴴ axisX = _
    rw [he,badLoop_flip.2]
  have hz (f : Mat2 → Mat2) (y : Sites tiny) : pull f U B 1 y = 0 := by
    simp [pull,B,uniformFace]
  have hx : carry xLinkᴴ axisX = axisX := by
    apply Subtype.ext
    have hc : axisX.val * xLink = xLink * axisX.val := by
      rw [xLink,Matrix.mul_smul,Matrix.smul_mul]
    rw [carry_val (isUnitaryMat_conjTranspose (adjoint_unitary xLink_su2)),
      conjTranspose_conjTranspose,Matrix.mul_assoc,hc,cancel_dagger (adjoint_unitary xLink_su2)]
  change pull (firstFrame .right) U B 1 x +
      carry xLinkᴴ (pull (firstFrame .right) U B 0 (before 0 x)) -
      (pull (secondFrame .right) U B 0 x +
        carry (U 2 (before 2 x))ᴴ (pull (secondFrame .right) U B 1 (before 2 x))) = _
  rw [ha,hb,hz,hz,map_zero,hx,zero_add,add_zero,sub_neg_eq_add]

theorem single_site_signs (x : Sites tiny) :
    source .right (datum x).1.1.1 (datum x).2 x = axisX + axisX ∧
    source .left (datum x).1.1.1 (datum x).2 x = -(axisX + axisX) := by
  rw [datum_source,datum_source,badLoop_defect,badLoop_defect]
  constructor
  · exact sub_neg_eq_add _ _
  · change -axisX - axisX = -(axisX + axisX)
    abel

theorem cancellation_is_not_commutation (s : Side) (x : Sites box) :
    source s (doubleLinks box) (twoFaces box) x = 0 ∧
      (twoFaces box 0 x).val * plaquette (doubleLinks box) 0 1 x ≠
        plaquette (doubleLinks box) 0 1 x * (twoFaces box 0 x).val := by
  refine ⟨(exact_cancellation s x).2.2,?_⟩
  exact fun h => (exact_cancellation s x).1
    ((defect_zero_iff s (plaquette_unitary (fun a y =>
      adjoint_unitary (doubleLinks_su2 a y)) 0 1 x) _).mpr h)

theorem gauge_cannot_remove_source (s : Side) (g : Gauge box) (x : Sites box) :
    source s (nonAbelianGaugeTransform g.val (datum x).1.1.1) (act g (datum x).2) x ≠ 0 := by
  rw [source_gauge,datum_source]
  intro he
  have h := adj_inverse (g.unitary x) (defect s badLoop axisX)
  change adjMap (isUnitaryMat_conjTranspose (g.unitary x))
    (adjMap (g.unitary x) (defect s badLoop axisX)) = _ at h
  rw [he,map_zero] at h
  exact badLoop_nonzero s h.symm

theorem axis_big_rotation (s : Side) (A : LinkArray box) :
    faceCurl s (embed pole 1 A)
      (axial pole (B1Restrict.spike 0 (0 : Sites box) (4 * Real.pi))) 0 1 0 =
        (4 * Real.pi) • fromSeed pole := by
  rw [faceCurl_axis s pole_unit,B1Restrict.spike_flux (n := box) (a := 0) (b := 1) (by decide) (by decide)]

theorem invisible_large_force (s : Side) :
    ∃ A : LinkArray box, 2 * Real.pi < cyclicFlux A 0 0 ∧
      (∀ a x, embed pole 1 A a x = 1) ∧
      curlAdj s (embed pole 1 A) (axial pole (cyclicFlux A)) ≠ 0 := by
  obtain ⟨A,hf,he,_,hF,hn⟩ := large_flux (n := box) s pole_unit (by decide) (2 * Real.pi)
  refine ⟨A,hf,he,?_⟩
  intro hz
  apply hn
  rw [← hF,hz]
  funext a x
  simp [component,trPair]

theorem real_solution_breaks_gauss (s : Side) (c : Couplings) :
    ∃ z : ℝ → Extended tiny, Equations s c z ∧ GaussLaw (z 0).1 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), ¬ GaussLaw (z t).1 := by
  obtain ⟨z,_,he,h0,hv,_,_⟩ := obstruction s c (0 : Sites tiny)
  exact ⟨z,he,h0,hv.mono fun _ h hG => h (hG 0)⟩

theorem initially_commuting_fails (s : Side) (c : Couplings) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℝ → Extended box, Solves s c z ∧ (z 0).2 = 0 ∧ GaussLaw (z 0).1 ∧
      (∀ x, deriv (fun v => gauss (z v).1 x) 0 = 0) ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) ε, ¬ GaussLaw (z t).1 := by
  obtain ⟨z,_,hd,h0,hb,h⟩ := second_counterexample (n := box) s c
  obtain ⟨t,ht,hn⟩ := (h 0).2.2 ε hε
  exact ⟨z,hd,hb,h0,fun x => (h x).1,t,ht,fun hG => hn (hG 0)⟩

theorem compatible_small_angle_fails (s : Side) (c : Couplings) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℝ → Extended tiny, Equations s c z ∧ GaussLaw (z 0).1 ∧
      (∀ a x, ∃ r : ℝ, |r| < ε ∧ (z 0).2 a x = r • axisZ ∧
        plaquette (z 0).1.1.1 a (a+1) x = zLink r) ∧
      ∃ t ∈ Set.Ioo (0 : ℝ) ε, ¬ GaussLaw (z t).1 := by
  let θ := min ε Real.pi / 4
  have ht : 0 < θ := by unfold θ; positivity
  have hm : θ+θ < Real.pi := by unfold θ; linarith [min_le_right ε Real.pi,Real.pi_pos]
  obtain ⟨z,_,he,h0,hq,h⟩ := compatible_counterexample (n := tiny) s c ht hm
  obtain ⟨t,htt,hn⟩ := (h 0).2.2 ε hε
  refine ⟨z,he,h0,fun a x => ⟨initialAngle θ a,?_,hq a x⟩,t,htt,fun hG => hn (hG 0)⟩
  rw [initialAngle]
  split
  · rw [abs_neg,abs_of_pos (add_pos ht ht)]
    unfold θ
    linarith [min_le_left ε Real.pi]
  · rwa [abs_zero]

theorem permanent_cancellation (s : Side) (c : Couplings) :
    ∃ z : ℝ → Extended box, Equations s c z ∧ ∀ t, GaussLaw (z t).1 ∧
      ∀ x, defect s (plaquette (z t).1.1.1 0 1 x) ((z t).2 0 x) ≠ 0 := by
  obtain ⟨z,_,he,h⟩ := cancellation_solution (n := box) s c
  exact ⟨z,he,fun t => ⟨(h t).2.1,fun x => ((h t).2.2 x).1⟩⟩

theorem shifted_zero_level_fails (s : Side) (c : Couplings) :
    ∃ z : ℝ → Extended tiny, Equations s c z ∧
      (∀ y, gauss (z 0).1 y + axisZ.val = 0) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), gauss (z t).1 0 + axisZ.val ≠ 0) := by
  let x : Sites tiny := 0
  have hn : source s (datum x).1.1.1 (datum x).2 x ≠ 0 := by
    rw [datum_source]
    exact badLoop_nonzero s
  obtain ⟨z,he,_,_,_,_,_,hG,_,hv⟩ := corrected_obstruction s c _ _ (datum_physical x) x hn
    (fun _ _ => axisZ) (differentiableAt_const (fun _ : Sites tiny => axisZ))
  exact ⟨z,he,hG,hv⟩

theorem central_is_enough (s : Side) (K : Color) :
    defect s (-1) K = 0 := by
  rw [defect_zero_iff s (by simp [IsUnitaryMat])]
  simp

theorem flat_first_order_only (s : Side) :
    defect s 1 axisZ = 0 ∧ faceAcceleration s 1 axisZ axisX ≠ 0 := by
  refine ⟨defect_one s axisZ,fun h => ?_⟩
  have hp : IsUnitaryMat (1 : Mat2) := by simp [IsUnitaryMat]
  have hx := diagonal_anticommutes ((faceAcceleration_zero_iff s hp _ _).mp h).2
  rw [axisX_sq] at hx
  have hh := congrArg (fun M : Mat2 => M 0 0) hx
  norm_num at hh

theorem same_energy_different_motion (c : Couplings) :
    ∃ z : ℝ → Extended tiny, Solves .right c z ∧
      (∀ t, total c (reframeState (z t)) = total c (z t)) ∧
      ¬ Solves .left c (fun t => reframeState (z t)) := by
  have ht : 0 < Real.pi / 4 := by positivity
  have hm : Real.pi / 4 + Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨z,hz,he,_⟩ := compatible_counterexample (n := tiny) .right c ht hm
  have hd := (equations_iff .right c _).mp he
  have hu : Physical (z 0).1 := by rw [hz]; exact links_su2 tiny _
  exact ⟨z,hd,fun t => reframe_energy c _ (hd.physical hu t),compatible_frames ht hm hd hz⟩

theorem large_hamiltonian_path (s : Side) (c : Couplings) (hc : c.lam = 0 ∨ c.v^2 = 1)
    (M : ℝ) :
    ∃ y : ℝ → RealState box, M < (y 0).2.2 0 0 ∧
      B1Restrict.hamiltonPath (B1Restrict.coverEnergy pole c.m c.r c.gY 1) 0
        (fun t => (y t).1) (fun t => (y t).2.1) ∧
      (∀ t, GaussLaw (vacuumState pole (y t)).1) ∧
      deriv (fun v => (y v).2.1) 0 ≠ 0 := by
  obtain ⟨A,y,hM,_,hy,hd,he,hG,hf,hr,hn⟩ :=
    large_flux_motion (n := box) s pole_unit (by decide) c hc M
  have ha : Continuous (fun t => (y t).1) :=
    continuous_iff_continuousAt.mpr fun t => (hd.parts t).1.continuousAt
  have hw := (constrained_axis_iff (ψ := 0) (E := fun t => (y t).2.1)
    (F := fun t => (y t).2.2) (c := c) s pole_unit ha (hf 0)).mp
      ⟨(equations_iff _ _ _).mpr he,hG⟩
  exact ⟨y,by rw [hy]; exact hM,hw.1,hG,hr.trans_ne hn⟩

end Tests

end SeedCore.V5.FaceB

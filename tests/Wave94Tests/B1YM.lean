import SeedCore.V5.YangMills.B1YMSystem

set_option autoImplicit false
set_option maxHeartbeats 380000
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

namespace Checks

open Tilt

def nonabelianLinks (n : Fin 3 → ℕ) : NonAbelianLinks n 2 :=
  fun a _ => if a = 0 then Complex.I • axisX.val else
    if a = 1 then Complex.I • axisZ.val else 1

theorem test_links (n : Fin 3 → ℕ) (a : Fin 3) (x : Sites n) :
    IsSU2Mat (nonabelianLinks n a x) := by
  unfold nonabelianLinks
  split
  · exact group_axis axisX_sq
  split
  · exact group_axis axisZ_sq
  · simp [IsSU2Mat]

def leftSpin : IsoSpinor := fun i => if i = 0 then ((1,0),(0,0)) else 0
def axialSpin : IsoSpinor := fun i => if i = 0 then ((1,0),(Complex.I,0)) else 0

theorem axial_nonzero :
    (jrInner axialSpin (isoActSpinor axisZ.val (onSpin axial axialSpin))).re = 2 := by
  norm_num [jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
    axialSpin, axisZ, onSpin, axial, Complex.I_mul_I]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem test_plaquette (x : Sites n) : plaquette (nonabelianLinks n) 0 1 x = -1 := by
  let X := Complex.I • axisX.val
  let Z := Complex.I • axisZ.val
  have he : X * Z = -(Z * X) := by
    unfold X Z
    rw [Matrix.smul_mul,Matrix.mul_smul,axes_anti,smul_neg,smul_neg,
      Matrix.smul_mul,Matrix.mul_smul]
  have hx : X * Xᴴ = 1 := (group_axis axisX_sq).2.1
  have hz : Z * Zᴴ = 1 := (group_axis axisZ_sq).2.1
  change X * Z * Xᴴ * Zᴴ = -1
  rw [he, neg_mul, neg_mul, Matrix.mul_assoc Z, hx, Matrix.mul_one, hz]

theorem test_wilson (x : Sites n) :
    wilsonPlaquetteAction (nonabelianLinks n) 0 1 x / 2 = 2 := by
  norm_num [wilsonPlaquetteAction, test_plaquette, wilsonActionMat]

theorem test_current (r : ℝ) (x : Sites n) :
    jrCurrent axisZ.val r (fun _ _ => 1) (fun _ => leftSpin) 2 x = 1 := by
  rw [jrCurrent_eval, Matrix.mul_one]
  norm_num [jrBond, jrInner, Fin.sum_univ_two, diracInner, pairInner, leftSpin,
    actSpinor_apply, axisZ, onSpin, hop, pauli, linearStep, Complex.I_mul_I]

end Checks

namespace Checks

open Tilt

theorem charge_vacuum : charge 0 = 0 := by
  apply color_ext
  intro K
  rw [charge_pair]
  simp [jrInner,diracInner,pairInner,trPair]

def twisted (n : Fin 3 → ℕ) : Phase n := ((nonabelianLinks n,0,0),0)

theorem twisted_physical (n : Fin 3 → ℕ) : Physical (twisted n) := test_links n

def rotor (n : Fin 3 → ℕ) : Phase n :=
  (((fun _ _ => 1),(fun _ => axisX),0),0,fun _ => axisZ)

theorem rotor_physical (n : Fin 3 → ℕ) : Physical (rotor n) := by
  intro a x
  simp [rotor,IsSU2Mat]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem test_twisted (c : Couplings) (t : ℝ) :
    GaussLaw (flow c t ⟨twisted n,twisted_physical n⟩).val := by
  rw [flow_gauss_law]
  intro x
  simp [gauss,twisted,covDivE,bracket,charge_vacuum]

theorem test_torque (x : Sites n) : gauss (rotor n) x 0 1 = 2 * Complex.I := by
  simp [gauss,rotor,covDivE,bracket,charge_vacuum,axisX,axisZ]
  ring

theorem test_nonzero_gauss (c : Couplings) (t : ℝ) (x : Sites n) :
    gauss (flow c t ⟨rotor n,rotor_physical n⟩).val x 0 1 = 2 * Complex.I := by
  rw [(flow_invariants c ⟨rotor n,rotor_physical n⟩ t).2.2 x]
  exact test_torque x

def spotGauge (x : Sites n) : Gauge n :=
  ⟨fun y => if y = x then xLink else 1, by
    intro y
    change IsSU2Mat (if y = x then xLink else 1)
    split
    · exact xLink_su2
    · simp [IsSU2Mat]⟩

theorem xLink_entry (M : Mat2) :
    (xLink * M * xLinkᴴ) 0 1 = M 1 0 := by
  rw [xLink,conjTranspose_smul,herm,Complex.star_def,Complex.conj_I,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp [axisX]

/-- Niezależne cechowanie w jednym wierzchołku zmienia znak składowej
w tym wierzchołku na całej trajektorii i pozostawia resztę bez zmian. -/
theorem test_local_gauge (c : Couplings) (t : ℝ) (x y : Sites n) :
    gauss (flow c t (transform (spotGauge x) ⟨rotor n,rotor_physical n⟩)).val y 0 1 =
      if y = x then -(2 * Complex.I) else 2 * Complex.I := by
  rw [flow_transformed_gauss]
  by_cases hy : y = x
  · subst y
    simp only [spotGauge,ite_true,xLink_entry]
    simp [gauss,rotor,covDivE,bracket,charge_vacuum,axisX,axisZ]
    ring
  · simp [spotGauge,hy,test_torque]

theorem test_both_forces (x : Sites n) :
    let c : Couplings := ⟨1,1,1,1,0,zero_le_one⟩
    let p := force c (Balanced.datum n).1
    trPair (p.1 2 x).val Balanced.axis.val = 6 ∧
    trPair (p.2 x).val Balanced.axis.val = -8 := by
  let c : Couplings := ⟨1,1,1,1,0,zero_le_one⟩
  simpa only [c,mul_one] using Balanced.feedback c x

/-- Dwa źródła bozonowe dodają się dla nieprzemiennych łączy.
Żaden spinor ani pęd początkowy nie jest potrzebny. -/
def tilted (n : Fin 3 → ℕ) (θ : ℝ) : Phase n :=
  ((Tilt.links n θ,fun _ => axisX,0),0)

theorem tilted_physical (n : Fin 3 → ℕ) (θ : ℝ) : Physical (tilted n θ) :=
  links_su2 n θ

theorem tilted_law (θ : ℝ) : GaussLaw (tilted n θ) := by
  intro x
  simp [gauss,tilted,covDivE,bracket,charge_vacuum]

theorem test_tilted_force (c : Couplings) (θ : ℝ) (x : Sites n) :
    trPair ((force c (tilted n θ).1).1 1 x).val axisZ.val = 4 * Real.sin (θ+θ) := by
  have he := electric_force_local c (tilted n θ).1 1 x axisZ
    ((tilted_physical n θ).unitary 1 x)
  change _ = magneticForce (Tilt.links n θ) 1 x axisZ +
    trPair (bracket axisX (adj (adjoint_unitary (zLink_su2 θ)) axisX)).val axisZ.val +
    jrCurrent axisZ.val c.r (Tilt.links n θ) 0 1 x at he
  rw [he,Tilt.magnetic,higgs_torque,Submodule.coe_smul,trPair_smul_left,vacuum_current]
  have h : trPair axisZ.val axisZ.val = 1 := by rw [axisZ_seed]; exact seed_length pole_unit
  rw [h]
  ring

theorem test_tilted_trajectory (c : Couplings) (x : Sites n) :
    ∃ z : ℝ → Phase n, z 0 = tilted n (Real.pi/4) ∧ LocalDynamics c z ∧
      (∀ t, GaussLaw (z t)) ∧
      HasDerivAt (fun t => trPair ((z t).2.1 1 x).val axisZ.val) 4 0 := by
  let s : Data n := ⟨tilted n (Real.pi/4),tilted_physical n _⟩
  let z := fun t => (flow c t s).val
  have he : z 0 = tilted n (Real.pi/4) := congrArg Subtype.val (flow_zero c s)
  have hd : LocalDynamics c z := flow_local c s
  refine ⟨z,he,hd,fun t => (flow_gauss_law c s t).mpr (tilted_law _),?_⟩
  have hp := (hd.2 0).2.2.1 1 x axisZ
  rw [he,electricRHS_eq,test_tilted_force,show Real.pi/4 + Real.pi/4 = Real.pi/2 by ring,
    Real.sin_pi_div_two,mul_one] at hp
  exact hp

theorem test_quartic (x : Sites n) :
    let c : Couplings := ⟨0,0,0,1,0,zero_le_one⟩
    (force c (Homogeneous.state n axisZ 1 0).1).2 x = (-4 : ℝ) • axisZ := by
  let c : Couplings := ⟨0,0,0,1,0,zero_le_one⟩
  have h : trPair axisZ.val axisZ.val = 1 := by rw [axisZ_seed]; exact seed_length pole_unit
  have he := congrFun (Homogeneous.scalar (n := n) c axisZ 1 0) x
  norm_num [Homogeneous.acceleration,c,h] at he
  exact he

end Checks

end SeedCore.V5.B1YM

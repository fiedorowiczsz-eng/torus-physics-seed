import SeedCore.V5.FaceFlux.FaceBWitness
import SeedCore.V5.FaceFlux.FaceBSecond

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
Obstrukcja drugiego rzędu przy początkowym B = 0. Pozostawiamy
nierozpraszający się przez dywergencję pęd E₀ = σ₁, E₁ = E₂ = 0
na stałych w przestrzeni łączach kontrprzykładu. Wszystkie początkowe
komutatory z B znikają i G'(0) = 0, ale G''(0) jest niezerowe.
-/

open Filter Set
open scoped Topology
open SeedCore.V5.B1YM.Tilt

def quarter : Mat2 := zLink (Real.pi/4)
def turned : Color := carry quarter axisX
def transverse : Color := axisX + turned

theorem quarter_unitary : IsUnitaryMat quarter := adjoint_unitary (zLink_su2 _)

theorem quarter_sq : quarter * quarter = badLoopᴴ := by
  rw [quarter,zLink_mul,badLoop,zLink_dagger,neg_neg]
  congr 1
  ring

theorem transverse_ne : transverse ≠ 0 := by
  intro h
  have hn : turned = -axisX := eq_neg_of_add_eq_zero_right h
  have he : carry quarter turned = -axisX := by
    rw [turned,carry_mul quarter_unitary,quarter_sq,badLoop_flip.2]
  rw [hn,map_neg] at he
  have ht : turned = axisX := neg_inj.mp he
  exact badLoop_nonzero .right (by rw [defect_right,badLoop_flip.2,← hn,ht,sub_self])

theorem turned_flip : carry badLoop turned = -turned ∧ carry badLoopᴴ turned = -turned := by
  have hc : badLoop * quarter = quarter * badLoop := by
    rw [badLoop,quarter,zLink_mul,zLink_mul,add_comm]
  have hd : badLoopᴴ * quarter = quarter * badLoopᴴ := by
    rw [badLoop,quarter,zLink_dagger,zLink_mul,zLink_mul,add_comm]
  constructor
  · rw [turned,carry_mul quarter_unitary,hc,← carry_mul (adjoint_unitary badLoop_su2),
      badLoop_flip.1,map_neg]
  · rw [turned,carry_mul quarter_unitary,hd,
      ← carry_mul (isUnitaryMat_conjTranspose (adjoint_unitary badLoop_su2)),badLoop_flip.2,map_neg]

theorem startup_defect (s : Side) :
    defect s badLoop (-rotation s badLoop axisX turned) = -(transverse + transverse) := by
  cases s
  · rw [rotation_right,turned_flip.1,defect_right,map_neg,map_sub,badLoop_flip.2,
      map_neg,turned_flip.2,transverse]
    abel
  · rw [rotation_left,badLoop_flip.2,defect_left,map_neg,map_sub,map_neg,badLoop_flip.1,
      turned_flip.1,transverse]
    abel

def startingE (n : Fin 3 → ℕ) : Electric n := fun a _ => if a = 0 then axisX else 0

def startup (n : Fin 3 → ℕ) : Extended n :=
  (((links n (Real.pi/4),0,0),startingE n,0),0)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem tilted_law (θ : ℝ) : GaussLaw ((links n θ,0,0),startingE n,0) := by
  have hx : xLinkᴴ * axisX.val * xLink = axisX.val := by
    have hc : axisX.val * xLink = xLink * axisX.val := by
      rw [xLink,Matrix.mul_smul,Matrix.smul_mul]
    rw [Matrix.mul_assoc,hc,cancel_dagger (adjoint_unitary xLink_su2)]
  intro x
  have hdiv : covDivE (links n θ) (startingE n) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h : a = 0
    · subst a
      simp [startingE,links,hx]
    · simp [startingE,h]
  simp [gauss,hdiv,bracket,vacuum_charge]

theorem startup_law : GaussLaw (startup n).1 := tilted_law _

theorem startup_source (s : Side) (x : Sites n) :
    source s (startup n).1.1.1 (-curl s (startup n).1.1.1 (startup n).1.2.1) x =
      -(transverse + transverse) := by
  let U := links n (Real.pi/4)
  have he : plaquette U 0 1 x = badLoop := datum_loop x
  have hf : plaquette U 1 2 x = 1 := loop12 _ _
  have hg : plaquette U 2 0 x = 1 := by
    change 1 * xLink * (1 : Mat2)ᴴ * xLinkᴴ = 1
    rw [Matrix.one_mul,conjTranspose_one,Matrix.mul_one,xLink_su2.2.1]
  have hA : arm U (startingE n) 0 1 x = axisX := by simp [U,arm,startingE]
  have hB : arm U (startingE n) 1 0 x = turned := by simp [U,arm,startingE,links,turned,quarter]
  rw [source,Fin.sum_univ_three]
  change defect s (plaquette U 0 1 x) (-faceCurl s U (startingE n) 0 1 x) +
    defect s (plaquette U 1 2 x) _ + defect s (plaquette U 2 0 x) _ = _
  rw [hf,hg,defect_one,defect_one,add_zero,add_zero,faceCurl,he,hA,hB,startup_defect]

theorem leave_second {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {D : X} (hd : HasDerivAt (deriv f) D 0) (hn : D ≠ 0)
    (h0 : deriv f 0 = 0) (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ Ioo (0 : ℝ) ε, f t ≠ 0 := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f t ≠ 0 :=
    (leave_zero hd hn h0).filter_mono (nhdsWithin_mono _ (by
      intro t ht
      exact ne_of_gt ht))
  obtain ⟨t,ht,hd'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hε)).and he).exists
  by_contra! h
  have hc : f =ᶠ[𝓝 t] fun _ => 0 :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)).mono fun u hu => h u hu
  exact hd' ((hasDerivAt_const _ _).congr_of_eventuallyEq hc).deriv

theorem second_counterexample (s : Side) (c : Couplings) :
    ∃ z : ℝ → Extended n, z 0 = startup n ∧ Solves s c z ∧ GaussLaw (z 0).1 ∧
      (z 0).2 = 0 ∧ ∀ x, deriv (fun v => gauss (z v).1 x) 0 = 0 ∧
        deriv (deriv (fun v => gauss (z v).1 x)) 0 ≠ 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) ε, gauss (z t).1 x ≠ 0 := by
  have hp : Physical (startup n).1 := links_su2 n _
  obtain ⟨z,⟨hz,hd⟩,_⟩ := global_Cauchy s c (startup n) hp
  have hu : Physical (z 0).1 := by rw [hz]; exact hp
  have hb : (z 0).2 = 0 := by rw [hz]; rfl
  refine ⟨z,hz,hd,by rw [hz]; exact startup_law,hb,fun x => ?_⟩
  have hf : deriv (fun v => gauss (z v).1 x) 0 = 0 := by
    rw [hd.gauss_deriv hu,hb,source_zero,Submodule.coe_zero]
  have he := hd.gauss_second_rate hu hb x
  have hn : (source s (z 0).1.1.1 (-curl s (z 0).1.1.1 (z 0).1.2.1) x).val ≠ 0 := by
    rw [hz,startup_source]
    intro h
    have hh : -(transverse + transverse) = 0 := Subtype.ext h
    have hne := smul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) transverse_ne
    rw [two_smul] at hne
    exact hne (neg_eq_zero.mp hh)
  exact ⟨hf,fun h => hn (he.deriv.symm.trans h),leave_second he hn hf⟩

end SeedCore.V5.FaceB

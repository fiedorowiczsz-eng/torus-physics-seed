import SeedCore.V5.Optics.B5AxialBand
import SeedCore.V5.Optics.B5BendCritical
import SeedCore.V5.Optics.B5BendExterior
import SeedCore.V5.Optics.B5BendStraight
import SeedCore.V5.Optics.B5CFLExact
import SeedCore.V5.Optics.B5CFLFixed
import SeedCore.V5.Optics.B5CFLPolarization
import SeedCore.V5.Optics.B5CFLTransfer
import SeedCore.V5.Optics.B5LinearNoise
import SeedCore.V5.Optics.B5Outgoing
import SeedCore.V5.Optics.B5RayContinuation
import SeedCore.V5.Optics.B5RayInverse
import SeedCore.V5.Optics.B5RayMinimum
import SeedCore.V5.Optics.B5RayPlanarity
import SeedCore.V5.Optics.B5RayPunctured
import SeedCore.V5.Optics.B5RayRegular
import SeedCore.V5.Optics.B5RayReparam
import SeedCore.V5.Optics.B5ShapiroComparison
import SeedCore.V5.Optics.B5ShapiroConsistency
import SeedCore.V5.Optics.B5ShapiroCut
import SeedCore.V5.Optics.B5ShapiroInterface
import SeedCore.V5.Optics.B5ShapiroMetric
import SeedCore.V5.Optics.B5ShapiroPolynomial
import SeedCore.V5.Optics.B5ShapiroReadout
import SeedCore.V5.Optics.B5ShapiroRecognition
import SeedCore.V5.Optics.B5ShapiroRing

/-!
# Fermat rays, deflection, stability and delay

B5Stationary.schwarzschild_stationary and .ppn_stationary use the
variational principle with incoming positions. B5CFL.Medium.critical_boundary
gives the Jordan mode and B5Shapiro.full_delay_uniform treats axial layers.

A bounded dispersion experiment can coexist with instability of the very
same update. We exhibit arbitrarily close Gauss-compatible initial data
whose evolution in the counting ℓ² norm has strictly positive linear slope.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Sensitivity
open B5CFL B5Shapiro
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed (waveOmega0 waveK0)
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_DiscreteOpticalInvariants
open Filter Topology Real

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {dt : ℝ}

theorem critical_probe (hEven : ∀ a, Even (n a)) (h : 3*dt^2 = 1)
    (m : ℤ) (hc : 0 < cos (waveK0 n m / 2)) (φ : ℝ) :
    let M := homogeneous n 1 1 one_pos one_pos
    let k := waveK0 n m
    let z := wave (n := n) dt m φ
    M.HasJordan dt ∧ spectralRadius ℂ ((M.yee dt).baseChange ℂ) = 1 ∧
    HasDerivAt (yeeGroupSlow dt k) (clockCos dt (waveOmega0 n m) * ((cos (k/2))^3)⁻¹) 1 ∧
    (∀ j : ℕ, stateL2 ((step dt)^[j] z) ≤ waveBound n dt m) ∧
    ∀ δ : ℝ, 0 < δ → ∃ w : State n, stateL2 (w - z) < δ ∧
      (∀ j : ℕ, opticalGauss (fun _ _ => 1) ((step dt)^[j] w).2 = 0) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun j : ℕ => stateL2 ((step dt)^[j] w) / (j:ℝ))
        atTop (𝓝 c) := by
  intro M k z
  have ht : dt ≠ 0 := by intro hh; rw [hh] at h; norm_num at h
  have he : 3*dt^2 = 1*1 := by rw [h,one_mul]
  obtain ⟨hj,hr,hp,_⟩ := checker_boundary hEven one_pos one_pos he
  have hs := seed_shapiro_bridge m ht hc (axial_band h m)
  have bounded : ∀ j : ℕ, stateL2 ((step dt)^[j] z) ≤ waveBound n dt m :=
    fun j => (bounded_orbit h m hc φ j).1
  refine ⟨hj,hr,hs.2.2.2.2.2.2.2,bounded,?_⟩
  intro δ hδ
  let P : State n := (checkerField,0)
  have hn : 0 < stateL2 P :=
    stateL2_pos (fun e => checker_ne_zero n (congrArg Prod.fst e))
  let ε := (δ/2) / stateL2 P
  have hε : 0 < ε := div_pos (half_pos hδ) hn
  refine ⟨z + ε • P,?_,?_,_,mul_pos (abs_pos.mpr hε.ne') hp,
    linear_escape M (checker_K one_pos one_pos hEven)
      (corner_critical one_pos one_pos he) ε bounded⟩
  · rw [add_sub_cancel_left,stateL2_smul,abs_of_pos hε]
    dsimp only [ε]
    rw [div_mul_cancel₀ _ hn.ne']
    linarith
  · intro j
    funext x
    have hg : opticalGauss (fun _ _ => 1) z.2 = 0 := (bounded_orbit h m hc φ 0).2
    have ho : (z + ε • P).2 = z.2 := by simp [P]
    exact (M.gauss_iter dt (z + ε • P) j x).trans (by rw [ho]; exact congrFun hg x)

end SeedCore.V5.B5Sensitivity

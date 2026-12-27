import SeedCore.V5.LiePotential.LieACurl
import SeedCore.V5.LiePotential.LieALinks
import SeedCore.V5.LiePotential.LieADifferential
import SeedCore.V5.LiePotential.LieAEnergy
import SeedCore.V5.LiePotential.LieAProjection
import SeedCore.V5.LiePotential.LieAAxis
import SeedCore.V5.LiePotential.LieAForces
import SeedCore.V5.LiePotential.LieAGrading
import SeedCore.V5.LiePotential.LieAHamilton
import SeedCore.V5.LiePotential.LieARank
import SeedCore.V5.LiePotential.LieAFrame
import SeedCore.V5.LiePotential.LieAAxisForces
import SeedCore.V5.LiePotential.LieAParity
import SeedCore.V5.LiePotential.LieAGlobal
import SeedCore.V5.LiePotential.LieAUniform
import SeedCore.V5.LiePotential.LieAReduction
import SeedCore.V5.LiePotential.LieAFlow
import SeedCore.V5.LiePotential.LieANoether
import SeedCore.V5.LiePotential.LieAForceRank
import SeedCore.V5.LiePotential.LieAGauss
import SeedCore.V5.LiePotential.LieARadial
import SeedCore.V5.LiePotential.LieASymmetry
import SeedCore.V5.LiePotential.LieAInvariant
import SeedCore.V5.LiePotential.LieAMoment
import SeedCore.V5.LiePotential.LieAAxisHamilton
import SeedCore.V5.LiePotential.LieAFixed
import SeedCore.V5.LiePotential.LieALayer
import SeedCore.V5.LiePotential.LieAGaugeLift
import SeedCore.V5.LiePotential.LieAEdges
import SeedCore.V5.LiePotential.LieAExtension
import SeedCore.V5.LiePotential.LieADegenerate
import SeedCore.V5.LiePotential.LieASeparation
import SeedCore.V5.LiePotential.LieAInitial
import SeedCore.V5.LiePotential.LieARadialFlow
import SeedCore.V5.LiePotential.LieAStagger
import SeedCore.V5.LiePotential.LieATwo
import SeedCore.V5.LiePotential.LieARadialGauss
import SeedCore.V5.LiePotential.LieAWitness
import SeedCore.V5.LiePotential.LieAYukawa
import SeedCore.V5.LiePotential.LieARadialHamilton
import SeedCore.V5.LiePotential.LieARadialCriterion
import SeedCore.V5.LiePotential.LieARadialGlobal
import SeedCore.V5.LiePotential.LieARadialGauge
import SeedCore.V5.LiePotential.LieAAcceleration
import SeedCore.V5.LiePotential.LieAPulse
import SeedCore.V5.LiePotential.LieASpinModes
import SeedCore.V5.LiePotential.LieAGaussLoss

/-!
# Testy dodatnie i kontrprzykłady Architektury I

Ustalamy torus 2 × 2 × 2 i nieznikający współczynnik Wilsona.
Sprawdzamy oba znaki sprzężenia, osobliwość wykładnika, warunki
początkowe bez tła oraz sytuacje, w których redukcja jest niemożliwa.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM (Couplings Color fromSeed)
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1Restrict (transverse_axis currentAligned scalarBalanced
  oneFlowFields chargeLayer layerBackground layerBackground_start gaussLaw axisLinks
  constantHiggs crossed capMagnetic wilsonMagnetic axialFamily)

namespace Tests

abbrev cube : Fin 3 → ℕ := fun _ => 2

def base : Couplings := ⟨-3,1,0,1,1,by norm_num⟩
def chiral : Couplings := ⟨-3,1,2,1,1,by norm_num⟩

theorem cube_even (a : Fin 3) : Even (cube a) := ⟨1,rfl⟩

theorem base_mass : base.m + 3*base.r = 0 := by norm_num [base]

theorem test_full_conservation (s : Space cube) (K : Color) (t : ℝ) :
    orbit chiral (-2) (orbit chiral (-2) s t) (-t) = s ∧
    energy chiral (-2) (orbit chiral (-2) s t) = energy chiral (-2) s ∧
    spinNorm (orbit chiral (-2) s t).1.2 = spinNorm s.1.2 ∧
    totalColour K (orbit chiral (-2) s t) = totalColour K s := by
  obtain ⟨he,_,hn⟩ := orbit_invariants chiral (-2) s t
  refine ⟨orbit_reverse _ _ _ _,he,hn,?_⟩
  have hh := (orbit_spec chiral (-2) s).2.totalColour_eq K t 0
  rwa [orbit_zero] at hh

theorem test_rank_drop :
    dexp 1 0 testDirection ≠ 0 ∧
      dexp 1 (Real.pi • fromSeed pole) testDirection = 0 ∧
      dexp 1 (Real.pi • fromSeed pole) (fromSeed pole) = fromSeed pole := by
  have hn : testDirection ≠ 0 := by
    intro h
    have hh := congrArg (fun K : Color => K.val 0 1) h
    simp [testDirection,SeedCore.V5.B1Restrict.transverse] at hh
  refine ⟨by rwa [dexp_origin,one_smul],?_,by rw [dexp_radial,one_smul]⟩
  have hz : SeedCore.V5.B1Restrict.axis pole testDirection.val = 0 := transverse_axis
  rw [dexp_singular (q := 1) pole_unit Real.pi_ne_zero (by rw [one_mul,Real.sin_pi]),
    hz,mul_zero,zero_smul]

theorem test_rank_cases :
    Function.Bijective (dexp (-2) ((0 : ℝ) • fromSeed pole)) ∧
    ¬ Function.Bijective (dexp (-2) (Real.pi • fromSeed pole)) ∧
    ¬ Function.Bijective (dexp 0 ((1 : ℝ) • fromSeed pole)) := by
  have hs : Real.sin ((-2)*Real.pi) = 0 := by
    rw [neg_mul, Real.sin_neg, Real.sin_two_pi, neg_zero]
  simp only [dexp_bijective_iff pole_unit,hs]
  norm_num [Real.pi_ne_zero]

theorem test_zero_charge (s : JRState cube) :
    ∃ z : ℝ → JRState cube, z 0 = s ∧ Reduced base pole 0 z ∧
      orbit base 0 (axisLift pole s) = fun t => axisLift pole (z t) :=
  zero_charge_orbit (c := base) pole_unit rfl (Or.inr (by norm_num [base])) s

theorem test_negative_charge :
    ∃ z : ℝ → State2 cube, ExactPair base pole (-2) (layerState 0) z ∧
      (∀ t, (z t).1.1 ≠ 0 ∧ (z t).1.2 ≠ 0) ∧
      (z 0).2 = (0,0) ∧
      flux ((-2 : ℝ) • twoSpeciesCurrent base.r (-2) (z 0).2.1 (z 0).1.1 (z 0).1.2)
        2 0 0 = -16 ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
        fieldFlux (orbit base (-2) (axisLift pole (pairState pole (layerState (n := cube) 0))) t).1.1.1
          2 0 0 ≠ 0 := by
  obtain ⟨z,hz,hψ,h0,hJ,hB⟩ := neutral_excitation (c := base) (q := -2) pole_unit
    cube_even base_mass (by norm_num [base]) rfl (Or.inr (by norm_num [base])) (by norm_num)
  refine ⟨z,hz,hψ,h0,hJ.trans (by norm_num [base]),fun ε hε => ?_⟩
  obtain ⟨t,ht,hl,hn⟩ := hB ε hε
  exact ⟨t,ht,hl,hz.real_flux_ne pole_unit hn⟩

theorem test_large_flux :
    ∃ z : ℝ → State2 cube, ExactPair base pole 1 (movingLayer (4*Real.pi/1)) z ∧
      2*Real.pi < |flux (z 0).2.1 2 0 0| ∧
      HasDerivAt (fun t => flux (z t).2.1 2 0 0) (-1) 0 ∧
      links 1 (paint pole (z 0).2.1) = links 1 (paint pole 0) ∧
      wilsonMagnetic 1 (z 0).2.1 ≠ magnetic (z 0).2.1 ∧
      capMagnetic 1 (z 0).2.1 ≠ magnetic (z 0).2.1 := by
  obtain ⟨z,hz,_,hB,hd,hU,hw,hc,_⟩ := large_flux (c := base) (q := 1) pole_unit cube_even base_mass rfl
    (Or.inr (by norm_num [base])) one_ne_zero
  rw [one_mul] at hB
  exact ⟨z,hz,hB,hd,hU,hw,hc⟩

theorem test_positive_norm (t : ℝ) :
    0 < spinNorm (orbit base 1 (axisLift pole (pairState pole (movingLayer (n := cube) 0))) t).1.2 :=
  pair_orbit_norm_pos _ _ _ pole_unit layer_nonzero.1 t

theorem test_charge_layer :
    ∃ s : ℝ → SeedCore.L4_DiracWilsonWellPosed.State cube,
      oneFlowFields base.m base.r 1 layerBackground (chargeLayer,0,0) s ∧
      orbit base 1 (axisLift pole (liftState pole (chargeLayer,0,0))) =
        (fun t => axisLift pole (liftState pole (s t))) ∧
      ∀ t, axisGauss pole 1 layerBackground
        (orbit base 1 (axisLift pole (liftState pole (chargeLayer (n := cube),0,0))) t) = 0 :=
  plus_oneFlow (c := base) pole_unit rfl (Or.inr (by norm_num [base])) 1 _ _ (layerBackground_start 1)

theorem test_neutral_escape :
    gaussLaw (n := cube) 1 0 (embed pole 1 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (fun _ => crossed) ∧
    scalarBalanced (n := cube) pole base.lam base.v base.gY (fun _ => crossed) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
      orbit base 1 (axisLift pole (crossedData cube)) t ∉ Set.range (axisLift pole) :=
  neutral_escape base rfl one_ne_zero

theorem test_gauge_obstruction (R : Space cube → Space cube)
    (hr : ∀ s, R (axisLift pole s) = axisLift pole (axisGauge pole 1 (halfGauge 1) s))
    (he : ∀ s, electric (R s) 0 0 = electric s 0 0) :
    ¬ Dynamics base 1 (fun t => R (orbit base 1 (axisLift pole (crossedData cube)) t)) :=
  no_electric_extension base one_ne_zero (by decide) R hr he

theorem test_local_gauge (s : JRState cube) (g h : Sites cube → ℝ) :
    axisGauge pole 1 g (axisGauge pole 1 h s) = axisGauge pole 1 (g+h) s ∧
    jrGauss pole 1 0 (axisGauge pole 1 g s) = jrGauss pole 1 0 s ∧
    energy base 1 (axisLift pole (axisGauge pole 1 g s)) = energy base 1 (axisLift pole s) :=
  ⟨gauge_add pole_unit _ _ _ _,gauss_axisGauge pole_unit _ _ _ _,energy_axisGauge pole_unit _ _ _ _⟩

theorem test_gauge_lifts {y : ℝ → JRState cube} (hd : Reduced chiral pole 1 y) :
    (∀ h, orbit chiral 1 (axisLift pole (axisGauge pole 1 h (y 0))) =
      fun t => axisLift pole (axisGauge pole 1 h (y t))) ↔
    (∀ t, currentAligned pole chiral.r (embed pole 1 (y t).2.1) (y t).1) ∧
    (∀ t, scalarBalanced pole chiral.lam chiral.v chiral.gY (y t).1) :=
  nonloop_gauge_lifts_iff pole_unit one_ne_zero (fun _ => by change 1 < 2; decide) hd

theorem test_extension_exact (h : Sites cube → ℝ) :
    (∃ R, ExtendsGauge base pole_unit 0 h R) ∧
    ((∃ R, ExtendsGauge chiral pole_unit (-2) h R) ↔ ∀ x, h x = h 0) := by
  refine ⟨uncoupled_extension pole_unit base h,?_⟩
  rw [full_extension_iff]
  norm_num

theorem test_periodic_obstruction :
    let h : Sites cube → ℝ := fun x => if x = 0 then 0 else 2 * Real.pi
    (∀ x, SeedCore.L5_HopfEmbedding.residual pole 1 h x = 1) ∧
    ¬ ∃ R, ExtendsGauge base pole_unit 1 h R := by
  let h : Sites cube → ℝ := fun x => if x = 0 then 0 else 2 * Real.pi
  change (∀ x, SeedCore.L5_HopfEmbedding.residual pole 1 h x = 1) ∧
    ¬ ∃ R, ExtendsGauge base pole_unit 1 h R
  constructor
  · intro x
    by_cases hx : x = 0
    · simp [SeedCore.L5_HopfEmbedding.residual,h,hx,hopfRot]
    · simp [SeedCore.L5_HopfEmbedding.residual,h,hx,hopfRot,Real.sin_two_pi,Real.cos_two_pi]
  · rintro ⟨R,hR⟩
    have hc := hR.constant one_ne_zero (after 0 0)
    have hn : after 0 (0 : Sites cube) ≠ 0 :=
      SeedCore.V5.B1Restrict.after_ne_origin (by decide)
    simp [h,hn] at hc

theorem test_distinct_lifts :
    ∃ Ψ : ℝ → DoubletField cube,
      embeddedJRMaxwell pole base.m base.r base.gY 1 Ψ 0 0 ∧
      embed (n := cube) pole 1 (periodField 1) = embed pole 1 0 ∧
      orbit base 1 (axisState pole (Ψ 0) (periodField 1) 0) =
        (fun t => axisState pole (Ψ t) (periodField 1) 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧
        orbit base 1 (axisState pole (Ψ 0) 0 0) t ≠ axisState pole (Ψ t) 0 0 := by
  obtain ⟨Ψ,hd,_,_,_,_,_,hs,h₀⟩ :=
    singular_lift_separation (n := cube) (c := base) pole_unit one_ne_zero
      (even_size cube_even) (by norm_num [base]) rfl rfl
  exact ⟨Ψ,hd,periodField_invisible pole_unit one_ne_zero,hs,h₀⟩

theorem test_intrinsic_cover (s : ℝ → JRState cube) :
    (∀ t, ∃ X, AxisHamilton chiral pole (-2) (s t) X ∧ HasDerivAt s X t) ↔
      SeedCore.V5.B1Restrict.hamiltonPath
        (SeedCore.V5.B1Restrict.coverEnergy pole chiral.m chiral.r chiral.gY (-2))
        (fun t => (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) :=
  axis_intrinsic_iff_cover pole_unit chiral (-2) s

theorem test_radial_variation (s : Radial cube) :
    ∃! y : ℝ → Radial cube, y 0 = s ∧
      ∀ t, ∃ X, RadialHamilton chiral pole (-2) (y t) X ∧ HasDerivAt y X t := by
  simp only [radial_variation_iff pole_unit]
  exact radial_unique pole_unit chiral (-2) s

theorem test_radial_gauge {z : ℝ → Radial cube} (hd : RadialMotion chiral pole 1 z)
    (h b : Sites cube → ℝ) (t : ℝ) :
    RadialMotion chiral pole 1 (fun s => radialGauge pole 1 h (z s)) ∧
    radialEnergy chiral pole 1 (radialGauge pole 1 h (z t)) = radialEnergy chiral pole 1 (z 0) ∧
    jrGauss pole 1 b (radialGauge pole 1 h (z t)).1 = jrGauss pole 1 b (z 0).1 := by
  obtain ⟨he,_,hg⟩ := hd.invariants pole_unit b t 0
  exact ⟨hd.gauge pole_unit h, (radialEnergy_gauge pole_unit _ _ _ _).trans he,
    (gauss_axisGauge pole_unit _ _ _ _).trans hg⟩

theorem test_radial_source (P D : DiracField cube) :
    SourceAlong pole chiral.gY (join pole P D) ↔
      ∀ x, diracInner (P x) (axial (D x)) = 0 := by
  rw [sourceAlong_join pole_unit]
  norm_num [chiral]

theorem test_moving_higgs :
    ∃ z : ℝ → Radial cube, RadialMotion chiral pole 1 z ∧ (∀ t, radialGauss pole 1 0 (z t)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ (z t).2.1 ≠ 1 := by
  obtain ⟨z,_,hd,_,hG,hφ⟩ := chiral_layer_moves (c := chiral) pole_unit cube_even
    (by norm_num [chiral]) (by norm_num [chiral]) 1 0
  exact ⟨z,hd,fun t => (hG t).2,hφ⟩

theorem test_fixed_higgs_with_yukawa :
    let k : Couplings := ⟨0,1,2,1,1,by norm_num⟩
    let y : ℝ → JRState cube := fun t => (axialFamily pole k.gY pole (0,1) t,0,0)
    orbit k 1 (axisLift pole (y 0)) = (fun t => axisLift pole (y t)) ∧
      ∀ t x, jrDensity ((y t).1 x) = 4 := by
  let k : Couplings := ⟨0,1,2,1,1,by norm_num⟩
  have h := chiral_rest (n := cube) (c := k) pole_unit rfl rfl one_ne_zero
  exact ⟨h.1,h.2.2⟩

/-- Dla r = −1 prosta warstwa ma zerową rotację prądu. Po zmianie
spinorów warstwa z tym samym r wymusza B″(0) = −16. -/
theorem test_wilson_cancellation :
    let k : Couplings := ⟨3,-1,0,0,2,by norm_num⟩
    flux ((-2 : ℝ) • twoSpeciesCurrent (n := cube) k.r (-2) 0 layerD layerP) 2 0 0 = 0 ∧
    ∃ z : ℝ → State2 cube, ExactPair k pole (-2) tiltedState z ∧
      HasDerivAt (deriv (faceSignal z 2 0 0)) (-16) 0 ∧
      ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ → faceSignal z 2 0 0 t < 0 := by
  let k : Couplings := ⟨3,-1,0,0,2,by norm_num⟩
  obtain ⟨z,hz,_,_,_,ha,δ,hδ,hr⟩ := neutral_pulse (c := k) (q := -2) pole_unit cube_even
    (by norm_num [k]) rfl (Or.inl rfl) (by norm_num)
  refine ⟨?_,z,hz,ha.congr_deriv (by norm_num),δ,hδ,?_⟩
  · rw [neutral_curl cube_even]
    norm_num [k]
  · intro t ht htδ
    have hh := (hr t ht htδ).1
    nlinarith [sq_nonneg t]

theorem test_current_all_wilson (r q : ℝ) :
    diracWilsonCurrent (n := cube) r q 0 tiltedD 2 0 = 4 ∧
    diracWilsonCurrent (n := cube) r (-q) 0 tiltedP 2 0 = -4 ∧
    flux (q • twoSpeciesCurrent (n := cube) r q 0 tiltedD tiltedP) 2 0 0 = 8*q :=
  tilted_current cube_even r q

/-- Pełna orbita osiowa przy r = 1. Prawo abelowe zachodzi stale,
lecz testy wszystkich trzech generatorów zawodzą dowolnie blisko 0. -/
theorem test_gauss_loss :
    let s := axisLift (n := cube) pole (SpinModes.data pole base.m base.r 1 0)
    colourTest pole 1 0 s ∧
    (∀ t, axisGauss pole 1 0 (orbit base 1 s t) = 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ ¬colourTest pole 1 0 (orbit base 1 s t) := by
  obtain ⟨h₀,hg,hf⟩ := singular_gauss_loss (c := base) pole_unit cube_even one_ne_zero
    (by norm_num [base]) rfl (Or.inr (by norm_num [base]))
  exact ⟨h₀,fun t => (hg t).2.1,hf⟩

theorem test_transverse_beat :
    ∃ K : Color, ∀ t : ℝ,
      SeedCore.V5.B1Restrict.colourDensity K.val
        ((SpinModes.data (n := cube) pole base.m base.r 1 t).1 0) = 8 * Real.sin (6*t) := by
  obtain ⟨K,hK⟩ := SpinModes.transverse_density (n := cube) pole_unit base.m base.r 1
  refine ⟨K,fun t => ?_⟩
  rw [hK,parity_origin,show base.r = 1 from rfl,mul_one,mul_one]

end Tests
end SeedCore.V5.LieA

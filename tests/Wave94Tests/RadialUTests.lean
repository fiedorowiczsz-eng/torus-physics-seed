import SeedCore.V5.Sector.RadialUData
import SeedCore.V5.Sector.RadialUCopy
import SeedCore.V5.Sector.RadialUSpin
import SeedCore.V5.Sector.RadialUSources
import SeedCore.V5.Sector.RadialUBoson
import SeedCore.V5.Sector.RadialU
import SeedCore.V5.Sector.RadialUFrozen
import SeedCore.V5.Sector.RadialUCriterion
import SeedCore.V5.Sector.RadialURate
import SeedCore.V5.Sector.RadialUModes
import SeedCore.V5.Sector.RadialUWave
import SeedCore.V5.Sector.RadialUUniform
import SeedCore.V5.Sector.RadialUPolar
import SeedCore.V5.Sector.RadialUPolarSolution
import SeedCore.V5.Sector.RadialUSites
import SeedCore.V5.Sector.RadialUStanding
import SeedCore.V5.Sector.RadialUDelay
import SeedCore.V5.Sector.RadialUClock
import SeedCore.V5.Sector.RadialUPeriod
import SeedCore.V5.Sector.RadialUQuarticEq
import SeedCore.V5.Sector.RadialUAmplitude
import SeedCore.V5.Sector.RadialUQuartic
import SeedCore.V5.Sector.RadialUPeriodic

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! Regression tests for signs, multiplicities and dynamical limitations.
The numeric choices make losing either Wilson transport or a factor of
two visible in exact equalities. -/

namespace Tests

def coupled : Couplings := ⟨3, 5, 2, 7, -1, by norm_num⟩

def freeY : Couplings := ⟨-3, 5 / 2, 0, 7, -1, by norm_num⟩

def offVacuum : Couplings := ⟨3, -4, 0, 1, 0, by norm_num⟩

def offset : Couplings := ⟨0, 3, 3, 1, 2, by norm_num⟩

def driven : Couplings := ⟨0, 0, 2, 0, 1, by norm_num⟩

theorem frozen_both (b : Mode) (q : ℝ) (P D : ℝ → DiracField twoSites)
    (A E : ℝ → LinkArray twoSites) :
    LocalSystem (quartet freeY b q) (fun t => frozen (P t) (D t) (A t) (E t)) ↔
      DiracMaxwellTwoSpecies (-3) (5 / 2) q D P A E :=
  local_twoSpecies_iff freeY b q P D A E rfl (by norm_num [vacuum, freeY])

theorem wrong_vacuum (b : Mode) (P D : ℝ → DiracField oneSite)
    (A E : ℝ → LinkArray oneSite) :
    ¬ LocalSystem (quartet offVacuum b 0) (fun t => frozen (P t) (D t) (A t) (E t)) := by
  intro h
  have hv := ((local_zeroY_iff offVacuum b 0 P D A E rfl).mp h).2
  norm_num [vacuum, offVacuum] at hv

theorem probe_both_modes (b : Mode) (A : LinkArray twoSites) :
    ∃ P D : DiracField twoSites,
      Law (quartet coupled b 11) (frozen P D A 0) ∧
      (∀ x, diracInner (P x) (D x) = 0) ∧
      ∀ x, phiRHS (quartet coupled b 11) (frozen P D A 0).1 x (fromSeed pole) = -8 := by
  obtain ⟨P,D,hl,h⟩ := neutral_acceleration (c := coupled)
    (by norm_num [vacuum, coupled]) (by norm_num [coupled]) b 11 A
  refine ⟨P, D, hl, fun x => (h x).1, fun x => ?_⟩
  rw [frozen, phiRHS_lock, pole_pair, mul_one, (h x).2.2.2.2.1]
  norm_num [coupled]

theorem delayed_chiral :
    kg coupled .chiral (Delay.P₀ .chiral) (Delay.D₀ .chiral) 1 0 = 0 ∧
    sourceRate coupled .chiral 11 (Delay.P₀ .chiral) (Delay.D₀ .chiral) 0 1 0 = -24 := by
  refine ⟨Delay.acceleration_zero (by norm_num [vacuum, coupled]) _ _, ?_⟩
  rw [Delay.rate]
  norm_num [Delay.mixing, coupled]

theorem delayed_scalar :
    kg coupled .scalar (Delay.P₀ .scalar) (Delay.D₀ .scalar) 1 0 = 0 ∧
    sourceRate coupled .scalar 11 (Delay.P₀ .scalar) (Delay.D₀ .scalar) 0 1 0 = -20 := by
  refine ⟨Delay.acceleration_zero (by norm_num [vacuum, coupled]) _ _, ?_⟩
  rw [Delay.rate]
  norm_num [Delay.mixing, coupled]

theorem massive_chiral :
    ∃ P D : ℝ → DiracField twoSites,
      LocalSystem (quartet coupled .chiral 11) (fun t => frozen (P t) (D t) 0 0) ∧
      (∀ t, Law (quartet coupled .chiral 11) (frozen (P t) (D t) 0 0)) ∧
      ∀ t x, moment .chiral (P t x) ≠ 0 ∧ source coupled .chiral (P t x) (D t x) = 0 := by
  obtain ⟨P,D,hl,hg,h⟩ := Polar.massive_balanced (n := twoSites) (c := coupled)
    (by norm_num [vacuum, coupled]) (by norm_num [coupled]) 11
  refine ⟨P,D,hl,hg,fun t x => ⟨(h t x).2.2.2.1, ?_⟩⟩
  rw [source, (h t x).2.2.2.2, sub_self, mul_zero]

/-- λ=1 and v=2 give a slope of −12. The two opposite eigenvalues
here supply a nonzero source of +12 and exactly compensate this slope. -/
theorem compensation (b : Mode) :
    let P := uniformWave (n := oneSite) b 1 pole (fun t => 3 * t)
    let D := uniformWave (n := oneSite) b (-1) lower (fun t => 3 * t)
    LocalSystem (quartet offset b 11) (fun t => frozen (P t) (D t) 0 0) ∧
      ¬vacuum offset ∧ ∀ t x, source offset b (P t x) (D t x) = 12 := by
  dsimp only
  have hp : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hd : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine ⟨?_, by norm_num [vacuum, offset], ?_⟩
  · apply (local_lock_iff (n := oneSite) offset b 11
      (uniformWave b 1 pole (fun t => 3 * t)) (uniformWave b (-1) lower (fun t => 3 * t))
      0 0 1 0).mpr
    apply uniform_solution (n := oneSite) (c := offset) (b := b) (Or.inr rfl) 11 hp hd
      (θ := fun t => 3 * t) (η := fun t => 3 * t) (h := fun _ => 1) (v := fun _ => 0)
    · intro t
      exact ((hasDerivAt_id' t).const_mul 3).congr_deriv (by norm_num [offset])
    · intro t
      exact ((hasDerivAt_id' t).const_mul 3).congr_deriv (by norm_num [offset])
    · exact fun t => hasDerivAt_const t _
    · intro t
      exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by norm_num [slope, offset])
  · intro t x
    unfold uniformWave
    rw [wave_source offset b hp hd]
    norm_num [offset]

theorem genuine_oscillation (b : Mode) :
    LocalSystem (quartet driven b 11) (Standing.path driven b) ∧
      (∀ t, Law (quartet driven b 11) (Standing.path driven b t)) ∧
      ∀ x, Standing.radius driven.gY (Real.pi / 2) x ≠ Standing.radius driven.gY 0 x :=
  ⟨Standing.local_solution (Or.inr rfl) rfl rfl 11,
    fun t => (Standing.neutral driven b 11 t).1,
    Standing.nonconstant (by norm_num [driven])⟩

/-- A pure Wilson contribution with q = 11 and r = 5. At the second
site D carries a quarter turn relative to the first, P is uniform. -/
def bondP : DiracField twoSites := fun _ => (pole, pole)

def bondD : DiracField twoSites := fun x =>
  let z : ℂ := if x 0 = 0 then 1 else Complex.I
  ((0,z), (0,z))

theorem pure_Wilson (b : Mode) :
    Law (quartet coupled b 11) (frozen bondP bondD 0 0) ∧
    (∀ x, diracInner (bondP x) (bondD x) = 0) ∧
    twoSpeciesCurrent 0 11 0 bondD bondP 0 0 = 0 ∧
    currentR (quartet coupled b 11) (frozen bondP bondD 0 0).1 0 0 = 110 := by
  have hn : (after 0 (0 : Sites twoSites)) 0 ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frozen, law_lock_iff]
    funext x
    by_cases h : x 0 = 0 <;>
      norm_num [twoSpeciesGauss, divergence, diff, bondP, bondD, pole, h, diracDensity, normSq]
  · intro x
    simp [diracInner, pairInner, bondP, bondD, pole]
  · norm_num [twoSpeciesCurrent, diracWilsonCurrent, diracCurrent, chiralLinkCurrent,
      wilsonLinkCurrent, gridLink_zero, bondP, bondD, pole, hn, pauli, linearStep, pairInner]
  · rw [frozen, currentR_lock]
    norm_num [twoSpeciesCurrent, diracWilsonCurrent, diracCurrent, chiralLinkCurrent,
      wilsonLinkCurrent, gridLink_zero, bondP, bondD, pole, hn, pauli, linearStep, pairInner,
      coupled, Complex.mul_im]

theorem signed_gauss (b : Mode) (x : Sites twoSites) :
    gaussSU (quartet coupled b 11) (frozen bondP 0 0 0) x = 0 ∧
    gaussR (quartet coupled b 11) (frozen bondP 0 0 0) x = 22 := by
  rw [frozen, gaussSU_lock, gaussR_lock]
  norm_num [twoSpeciesGauss, divergence, diff, bondP, pole, diracDensity, normSq]

def reversedY : Couplings := ⟨0, 5, -2, 8, -1, by norm_num⟩

/-- A negative Yukawa coefficient, λ > 0 and a nonzero Wilson parameter.
These numbers require both the polarization exchange and a rescaling. -/
theorem quartic_both_modes (b : Mode) :
    ∃ (P D : ℝ → DiracField twoSites) (h v : ℝ → ℝ),
      LocalSystem (quartet reversedY b (-7))
        (fun t => lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t)) ∧
      (∀ t, Law (quartet reversedY b (-7))
        (lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t))) ∧
      (∀ t x, diracDensity (P t x) = 9 / 4 ∧ diracDensity (D t x) = 9 / 4 ∧
        source reversedY b (P t x) (D t x) = 9) ∧
      h 0 = 1 ∧ v 0 = 0 ∧
      ∃ T, 0 < T ∧ (∀ t, h (t + T) = h t ∧ v (t + T) = v t) ∧
        ∃ s, 0 < s ∧ s < T ∧ h s = 1 / 2 ∧ v s = 0 := by
  obtain ⟨P,D,h,v,hs,h₀,v₀,_,hG,hm,T,hT,_,_,hp,ht⟩ :=
    Quartic.periodic_solution (n := twoSites) (c := reversedY) (b := b) (Or.inr rfl)
      (by norm_num [reversedY]) (by norm_num [reversedY]) (by norm_num [reversedY]) (-7)
  refine ⟨P,D,h,v,hs,hG,?_,h₀,v₀,T,hT,hp,ht⟩
  intro t x
  obtain ⟨_,hP,hD,_,hS,_⟩ := hm t x
  rw [hD, hP, hS]
  norm_num [reversedY]

end Tests

end SeedCore.V5.RadialU

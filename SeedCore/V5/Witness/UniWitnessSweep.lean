import SeedCore.V5.Witness.UniWitnessExplicit
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Synthesis

open SeedCore.V5.Product SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced halfBranch capEnergy capMagnetic)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding join pi
open Topology
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {u : SeedPair} (hu : normSq u = 1)
  {c : Couplings} {b : Mode} {q v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

/-- Between any two consecutive windows the SAME orbit visits every
requested flux in the whole interval. The parameter is fixed before T. -/
def Visits (q M : ℝ) (N : ℕ) (w : ℝ → World n Four) :=
  ∀ k : ℕ, k < N → ∀ T : ℝ, |T| ≤ LightU.largeFlux q M →
    ∃ t ∈ Set.Icc (5*pi/12 + k*pi/2) (pi/12 + (k+1:ℝ)*pi/2), field (w t) = T

variable {N : ℕ} {M : ℝ} {w : ℝ → World n Four} {hu : normSq u = 1}

theorem Programmed.sweep (hp : Programmed hu h c b q M N v w) : Visits q M N w := by
  intro k hk T hT
  let a := 5*pi/12 + k*pi/2
  let d := pi/12 + (k+1:ℝ)*pi/2
  have ha : a ∈ window k := by
    refine ⟨?_,le_rfl⟩
    unfold a
    linarith [Real.pi_pos]
  have hd : d ∈ window (k+1) := by
    simp only [window,Set.mem_Icc,Nat.cast_add,Nat.cast_one,d,le_refl,true_and]
    linarith [Real.pi_pos]
  have had : a ≤ d := by unfold a d; linarith [Real.pi_pos]
  let f := fun t => (-1:ℝ)^k * field (w t)
  have hc : Continuous f := by
    have hw := hp.full.certified.regular.continuous
    unfold f field SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux
    fun_prop
  have hl := (hp.runs k hk.le a ha).1
  have hr := (hp.runs (k+1) hk d hd).1
  rw [pow_succ] at hr
  have hu' : |(-1:ℝ)^k * T| ≤ LightU.largeFlux q M := by simpa using hT
  have hI : (-1:ℝ)^k * T ∈ Set.Icc (f d) (f a) := by
    unfold f
    exact ⟨by linarith only [hr,(abs_le.mp hu').1],(abs_le.mp hu').2.trans hl⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' had hc.continuousOn hI
  exact ⟨t,ht,mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1:ℝ) ≠ 0)) he⟩

theorem repetitions (hu : normSq u = 1) (h : Even (n 0)) (c : Couplings) (b : Mode)
    (hy : c.gY = 0) (hv : vacuum c) (hq : q ≠ 0) (M : ℝ) (N : ℕ) (v : ℝ)
    (h₀ : sufficient c.r q M N ≤ v) :
    ∃! w, Programmed hu h c b q M N v w ∧ Visits q M N w := by
  obtain ⟨w,hw,he⟩ := explicit_launch hu h c b hy hv hq M N v h₀
  exact ⟨w,⟨hw,hw.sweep⟩,fun y hY => he y hY.1⟩

end SeedCore.V5.Synthesis

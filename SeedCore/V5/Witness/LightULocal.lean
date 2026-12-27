import SeedCore.V5.Witness.LightUSpin
import SeedCore.V5.Witness.LightUCurrent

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
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LightU

/-!
Checking the seven equations of the unrestricted local system on the
lift. In particular vanishing colour momentum is *derived* as a solution
of its tested equation for every K, with all four spinors present.
-/

theorem vacuum_radius : trPair (fromSeed pole).val (fromSeed pole).val = 1 := by
  change (trace (blochHiggs pole * blochHiggs pole)).re / 2 = 1
  rw [blochHiggs_sq, pole_unit]
  norm_num [trace_fin_two]

theorem colour_rhs (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ)
    (s : Reduced) (k : Fin 3) (x : Site) (K : Color) :
    colourRHS (model l hl b q) (lift s).1 k x K = 0 := by
  have hc (i : Fin 2) :
      jrCurrent K.val (model l hl b q).c.r (linksAt (model l hl b q) (lift s).1 i)
        ((lift s).1.2.2 i) k x = 0 :=
    colour_zero (-pol i * q) (potential s) (amp s.1) i k x K
  rw [colourRHS, magnetic_flat (U := (lift s).1.1.1) (fun _ _ => rfl)]
  simp only [hc, Finset.sum_const_zero]
  simp [lift, linkResponse, covariantDiff, trPair]

theorem scalar_rhs (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ)
    (s : Reduced) (x : Site) (K : Color) :
    phiRHS (model l hl b q) (lift s).1 x K = 0 := by
  have hz : trPair 0 K.val = 0 := by simp [trPair]
  simp [phiRHS, lift, adjointLaplacian, covariantDiff, hz, vacuum_radius, model, duo,
    zeroMass, sourceY, Model.y]

theorem Orbit.local_system {s : ℝ → Reduced} {q : ℝ} (h : Orbit q s)
    (l : ℝ) (hl : 0 ≤ l) (b : Mode) :
    LocalSystem (model l hl b q) (fun t => lift (s t)) := by
  intro t
  refine ⟨?_, ?_, h.potential_rate t, ?_, ?_, ?_, ?_⟩
  · intro k x
    simp [lift, linkSpeed]
    apply hasDerivAt_const
  · intro x
    exact hasDerivAt_const t (fromSeed pole)
  · intro i x
    rw [spinH_mode]
    exact h.matter_rate t i x
  · intro k x K
    rw [colour_rhs]
    exact hasDerivAt_const t (trPair (0 : Color).val K.val)
  · intro x K
    rw [scalar_rhs]
    exact hasDerivAt_const t (trPair (0 : Color).val K.val)
  · intro k x
    rw [current_pair, pair_source]
    exact h.electric_rate t k x

/-- The order on the L5 side is D,P. No change of the electromagnetic
solution or reparametrisation of time is made in extracting the fields. -/
theorem Orbit.two {s : ℝ → Reduced} {q : ℝ} (h : Orbit q s) :
    DiracMaxwellTwoSpecies 0 0 q (fun t => readD (lift (s t)))
      (fun t => readP (lift (s t))) (fun t => potential (s t)) (fun t => electric (s t)) := by
  have modes (t : ℝ) (x : Site) (i j : Fin 2) :
      SpinDeriv (fun u => matter (s u).1 i x j)
        ((-Complex.I) • diracWilsonH 0 0 (-pol i * q) (potential (s t))
          (fun y => matter (s t).1 i y j) x) t := by
    rw [SpinDeriv.iff_vector, dw_mode]
    exact hasDerivAt_pi.mp (h.matter_rate t i x) j
  refine ⟨fun t x => ?_, fun t x => ?_, h.potential_rate, ?_⟩
  · have hd := modes t x 1 1
    rw [show -pol 1 * q = q by simp [pol]] at hd
    exact hd
  · have hp := modes t x 0 0
    rw [show -pol 0 * q = -q by simp [pol]] at hp
    exact hp
  · intro t k x
    have he := h.electric_rate t k x
    rw [← pair_source q (s t)] at he
    exact he

theorem Orbit.embedded {s : ℝ → Reduced} {q : ℝ} (h : Orbit q s) :
    embeddedJRMaxwell pole 0 0 0 q
      (PairN.paired pole (fun t => readP (lift (s t))) (fun t => readD (lift (s t))))
      (fun t => potential (s t)) (fun t => electric (s t)) :=
  (embeddedJRMaxwell_iff_twoSpecies pole_unit 0 0 q _ _ _ _).mpr h.two

end SeedCore.V5.LightU

import SeedCore.V5.Witness.UniWitnessWindow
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

/-- Closed-form sufficient input. Any larger speed has the same guarantee. -/
def sufficient (r q M : ℝ) (N : ℕ) :=
  4 * LightU.largeFlux q M + 2 * Slab.ceilingJ r q * horizon N

theorem goal_positive (q M : ℝ) : 0 < LightU.largeFlux q M := by
  dsimp [LightU.largeFlux]
  positivity

theorem speed_positive (r q M : ℝ) (N : ℕ) : 0 < sufficient r q M N := by
  have ht := goal_positive q M
  unfold sufficient Slab.ceilingJ horizon
  positivity

theorem signed_lower {N k : ℕ} {r q M B t v : ℝ}
    (hv : sufficient r q M N ≤ v) (hk : k ≤ N) (ht : t ∈ window k)
    (he : |2 * B - Real.sin (2*t) * v| ≤ Slab.ceilingJ r q * t) :
    LightU.largeFlux q M ≤ (-1:ℝ)^k * B := by
  have hp := (speed_positive r q M N).le.trans hv
  obtain ⟨_,hu,hs⟩ := in_window hk ht
  have hm := mul_le_mul_of_nonneg_right hs hp
  have hd := mul_le_mul_of_nonneg_left hu (show 0 ≤ Slab.ceilingJ r q by
    unfold Slab.ceilingJ; positivity)
  have he' : |(-1:ℝ)^k * (2 * B - Real.sin (2*t) * v)| ≤ Slab.ceilingJ r q * t := by
    simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using he
  unfold sufficient at hv
  linarith only [hv,hm,hd,(abs_le.mp he').1]

theorem path_estimate (h : Even (n 0)) (c : Couplings) (q v : ℝ) {t : ℝ} (ht : 0 < t) :
    |2 * signal (path h c q v t) - Real.sin (2*t) * v| ≤ Slab.ceilingJ c.r q * t := by
  let w := Slab.evolve c.m c.r q (Slab.kick v)
  have hw : Slab.Dynamics c.m c.r q w := Slab.evolve_dynamics _ _ _ _
  have hn : (∑ y, diracDensity (Slab.up (w 0).1 y)) = 1 := by
    rw [show w 0 = Slab.kick v from Slab.evolve_zero _ _ _ _]
    exact Slab.initial_pop
  have hj (s : ℝ) : |Slab.drive c.r q (w s)| ≤ Slab.ceilingJ c.r q :=
    Slab.estimate _ _ _ ((Slab.massive_norms hw s).1.trans hn)
      ((Slab.massive_norms hw s).2.trans hn)
  have hb := finite_time_bound (B := fun s => Slab.induction (w s))
    (V := fun s => Slab.rate (w s)) (J := fun s => Slab.drive c.r q (w s))
    (Slab.flux_velocity hw) (Slab.field_equation hw) hj
    (by rw [show w 0 = Slab.kick v from Slab.evolve_zero _ _ _ _]; exact (Slab.launch_velocity v).1) ht
  rw [show w 0 = Slab.kick v from Slab.evolve_zero _ _ _ _,(Slab.launch_velocity v).2] at hb
  rw [path,Function.comp_apply,signal_slab]
  exact hb

end SeedCore.V5.Synthesis

import SeedCore.V5.Sector.UniPairRadiation
import SeedCore.V5.Sector.UniPairExchange
import SeedCore.V5.Witness.UniOutside
import SeedCore.V5.Witness.PullGridRadial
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

namespace SeedCore.V5.Counterflow

open SeedCore.V5.Product SeedCore.V5.Slab SeedCore.V5.LightU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies
open Topology

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

open SeedCore.V5.PullGrid SeedCore.V5.LockU
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- A second family with arbitrary amplitude: energy is supplied by the
initial Maxwell data. Both Yukawa moments evolve together. -/
structure BalancedWave (c : Couplings) (b : Mode) (q : ℝ) (h : Even (n 0)) (F W : ℝ)
    (r : ℝ → RadialState n) : Prop where
  start : r 0 = (parity h).radial (prepared F W)
  radial : Solves c b q r
  full : Certified (quartet c b q) (toWorld ((parity h).radial (prepared F W))) 0 (toWorld ∘ r)
  fixed : ∀ t, Fixed (toWorld (r t))
  law : ∀ t, Law (quartet c b q) (toWorld (r t))
  higgs : ∀ t, (r t).2.2.1 = 1 ∧ (r t).2.2.2 = 0
  observations : ∀ t x,
    diracInner ((r t).1.1 x) ((r t).1.2 x) = 0 ∧ diracDensity ((r t).1.1 x) = 6 ∧
    diracDensity ((r t).1.2 x) = 6 ∧
    moment b ((r t).1.1 x) = moment b ((r t).1.2 x) ∧
    RadialU.source c b ((r t).1.1 x) ((r t).1.2 x) = 0
  current : ∀ t, twoSpeciesCurrent c.r q (r t).2.1.1 (r t).1.2 (r t).1.1 = 0
  magnetic : ∀ t, flux (r t).2.1.1 2 0 0 = F * Real.cos (2*t) + W * Real.sin (2*t)
  response : F = 0 → Jet (fun s => moment b ((r s).1.1 0) - 4) 2
    (-2 * q * W * (if b = .scalar then 4 else -4))
  beyond : q ≠ 0 → pi/2 < |q * W| → Outside q (r (pi/4)).2.1.1

theorem signal_start {F W : ℝ} (hr : c.r = 0) (hz : Solves c b q z)
    (hp : ∀ t, project (z t) = z t) (hi : z 0 = prepared F W) (t : ℝ) :
    flux (z t).2.1.1 2 0 0 = F * Real.cos (2*t) + W * Real.sin (2*t) := by
  rw [signal_exact hr hz hp,hi]
  simp [inductionAt,rateAt,prepared,sheet,pulse,occupied,shifted_ne]

theorem quarter {F W : ℝ} {r : ℝ → RadialState n}
    (hs : ∀ t, flux (r t).2.1.1 2 0 0 = F * Real.cos (2*t) + W * Real.sin (2*t))
    (hq : q ≠ 0) (hW : pi/2 < |q * W|) :
    Outside q (r (pi/4)).2.1.1 := by
  apply (outside_iff hq _).mpr
  refine ⟨2,0,0,?_⟩
  rw [hs,show 2*(pi/4) = pi/2 by ring,Real.cos_pi_div_two,Real.sin_pi_div_two,
    mul_zero,mul_one,zero_add]
  exact hW

end SeedCore.V5.Counterflow

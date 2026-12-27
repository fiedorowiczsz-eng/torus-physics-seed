import SeedCore.V5.Witness.UniSignsResults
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

/-- The state in the full model which also accepts *arbitrary* two-species
data. There is no choice of lift depending on the strength of the field. -/
def data (s : Duo n) : State2 n := ((readD s,readP s),s.1.2.1,s.2.2)

def put (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n) :=
  storeAt hu (quartet c b q) (data s)

def field (s : World n Four) : ℝ := flux s.1.2.1 2 0 0

def comparePath (u : SeedPair) (q : ℝ) (w : ℝ → World n Four) :=
  axisPath u q (detector ∘ w) (fun t => (w t).1.2.1) (fun t => (w t).2.2)

theorem put_potential (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n) :
    (put hu c b q s).1.2.1 = s.1.2.1 := by
  change gaugeLinks 0 s.1.2.1 = _
  funext a x; simp [gaugeLinks]

theorem put_field (c : Couplings) (b : Mode) (q : ℝ) (s : Duo n) :
    field (put hu c b q s) = signal s := by
  rw [field,put_potential,signal]

theorem put_current (hz : ReplicatedLaunch h c b q v z) (t : ℝ) :
    currentR (quartet c b q) (put hu c b q (z t)).1 = currentR (duo c b q) (z t).1 :=
  (GaugeU.currentR_invariant (quartet c b q) (axisGauge (fun _ => hu)) 0
    (companion (z t)).1).trans (hz.four.current t)

theorem compare_put (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → Duo n) :
    comparePath u q (put hu c b q ∘ z) = old u q z := by
  have he (s : Duo n) : detector (put hu c b q s) = take u s := readAt_store hu _ (data s)
  simp only [comparePath,old,Function.comp_def,he,put_potential]
  rfl

/-- All charges, the neutral pair, the exact old equations and the
Hamiltonian energy are evaluated on a single, unrestricted solution. -/
structure Realized (h : Even (n 0)) (c : Couplings) (b : Mode)
    (q v : ℝ) (w : ℝ → World n Four) : Prop where
  certified : Certified (quartet c b q) (put hu c b q (start h v)) 0 w
  law : ∀ t, Law (quartet c b q) (w t)
  population : ∀ t, particles (quartet c b q) (w t) = 2 * (parity h).degree
  positive : ∀ t, 0 < particles (quartet c b q) (w t)
  projected : embeddedJRMaxwell u c.m c.r 0 q (detector ∘ w)
    (fun t => (w t).1.2.1) (fun t => (w t).2.2)
  reduction : ∃ r : ℝ → State2 n, r 0 = data (start h v) ∧ MaxwellPath c q r ∧
    ∀ t, FrozenState c b q u (r t) (w t) ∧ (r t).1.1 ≠ 0 ∧ (r t).1.2 ≠ 0 ∧
      (∀ x, diracDensity ((r t).1.2 x) = diracDensity ((r t).1.1 x)) ∧
      (∑ x, diracDensity ((r t).1.1 x)) = (parity h).degree ∧
      (∑ x, diracDensity ((r t).1.2 x)) = (parity h).degree
  abelian : ∀ t, jrGauss u q 0 (detector (w t),(w t).1.2.1,(w t).2.2) = 0
  initial_potential : (w 0).1.2.1 = 0
  initial_field : field (w 0) = 0
  initial_rate : -flux (w 0).2.2 2 0 0 = v
  initial_curl : flux (currentR (quartet c b q) (w 0).1) 2 0 0 = -2 * q
  initial_current : currentR (quartet c b q) (w 0).1 2 0 = -2 * q
  axial : c.m = 0 → c.r = 0 → ∀ t, densityAligned u (detector (w t)) ∧
    currentAligned u 0 (embed u q (w t).1.2.1) (detector (w t)) ∧
    scalarBalanced u c.lam c.v 0 (detector (w t))

end SeedCore.V5.Synthesis

import SeedCore.V5.Witness.TwistAscent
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

variable {K : ℝ}

/-- The strict test decides *crossing*, including the equality case.
On the other side of a turning point the orbit cannot jump over a forbidden interval. -/
theorem Orbit.crossing (s : Orbit K) (hK : 0 < K) {r : ℝ} (hr : 0 < r) (hr' : r ≤ pi) :
    (∃ t : ℝ, 0 < t ∧ r < |s.u t|) ↔ 2*r^2 < K * drop r := by
  constructor
  · rintro ⟨t,_,ht⟩
    rw [abs_of_nonneg (s.nonnegative hK t)] at ht
    by_contra! h
    exact (not_le_of_gt ht) (s.barrier hK hr hr' (by unfold budget; linarith) t)
  · intro h
    obtain ⟨t,ht,he⟩ := s.exceeds hK hr hr' (by unfold budget; linarith)
    exact ⟨t,ht,he.trans_le (le_abs_self _)⟩

theorem Orbit.stays (s : Orbit K) (hK : 0 < K) {r : ℝ} (hr : 0 < r) (hr' : r ≤ pi) :
    (∀ t, |s.u t| ≤ r) ↔ K * drop r ≤ 2*r^2 := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨t,_,ht⟩ := (s.crossing hK hr hr').mpr h'
    exact (not_le_of_gt ht) (h t)
  · intro h t
    rw [abs_of_nonneg (s.nonnegative hK t)]
    exact s.barrier hK hr hr' (by unfold budget; linarith) t

theorem Orbit.large (s : Orbit K) (hK : 0 < K) :
    (∃ t : ℝ, 0 < t ∧ pi < |s.u t|) ↔ pi^2 < K * Real.sin pitch := by
  rw [s.crossing hK Real.pi_pos le_rfl,drop_pi]
  constructor <;> intro h <;> linarith

theorem Orbit.ceiling (s : Orbit K) (t : ℝ) : s.u t < 2*pi := by
  by_contra! h
  have he := s.allowed t (by positivity : 0 ≤ 2*pi) h
  rw [budget,drop,Real.sin_add_two_pi] at he
  nlinarith [Real.pi_pos]

end SeedCore.V5.Twist

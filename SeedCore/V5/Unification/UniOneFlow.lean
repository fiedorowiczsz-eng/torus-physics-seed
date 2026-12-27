import SeedCore.V5.Unification.UniOne
import SeedCore.L7_OneFlowTrajectory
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

open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open SeedCore.V5.RadialU

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Direct bridge to the actual archived structure. All five fields
are recovered from a full trajectory and the single initial level. -/
theorem oneFlow_iff (c : Couplings) (b : Mode) (q : ℝ) (bg : Sites n → ℝ)
    (hy : c.gY = 0) (hv : vacuum c) (s : State n) (z : ℝ → State n) :
    OneFlow c.m c.r q bg s z ↔
      Certified (quartet c b q) (oneState s) 0 (oneState ∘ z) ∧
      Level (quartet c b q) q bg (oneState s) := by
  constructor
  · intro h
    have hg := h.gauss 0
    rw [h.start] at hg
    exact ⟨certify (congrArg oneState h.start) ((one_motion c b q hy hv z).mpr h.dyn)
      (fun t => stored_valid (((z t).1,0),(z t).2)),(one_gauss c b q _ _).mpr hg⟩
  · rintro ⟨hc,hl⟩
    refine ⟨one_injective hc.start,(one_motion c b q hy hv z).mp hc.evolves,?_,?_,?_⟩
    · intro t
      apply (one_gauss c b q bg (z t)).mp
      change Level (quartet c b q) q bg ((oneState ∘ z) t)
      exact ⟨fun x => (hc.colour t x).trans (hl.1 x),fun x => by
        rw [hc.additive]; exact hl.2 x⟩
    · intro t
      rw [← one_number c b q (z t),← one_number c b q s]
      exact hc.total_all t
    · intro t
      rw [← one_energy c b q hy hv (z t),← one_energy c b q hy hv s]
      exact hc.energy_all t

/-- All full non-Abelian competitors agree without any condition at
later times. The chosen charge level never alters the equations. -/
theorem oneFlow_unique (c : Couplings) (b : Mode) (q : ℝ) (bg : Sites n → ℝ)
    (hy : c.gY = 0) (hv : vacuum c) (s : State n) (hg : gaussDW q bg s.1 s.2.2 = 0) :
    ∃! z : ℝ → State n, OneFlow c.m c.r q bg s z ∧
      Certified (quartet c b q) (oneState s) 0 (oneState ∘ z) ∧
      ∀ t, Level (quartet c b q) q bg (oneState (z t)) := by
  obtain ⟨z,h,hz⟩ := one_flow c.m c.r q bg s hg
  exact ⟨z,⟨h,((oneFlow_iff c b q bg hy hv s z).mp h).1,
    fun t => (one_gauss c b q bg _).mpr (h.gauss t)⟩,fun y h => hz y h.1⟩

end SeedCore.V5.Product

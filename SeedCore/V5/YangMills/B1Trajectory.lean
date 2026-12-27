import SeedCore.V5.YangMills.B1ChargedAxis
import SeedCore.V5.YangMills.B1RestrictOneFlow
import SeedCore.L7_OneFlowTrajectory

/-!
The comparison is at the level of the unchanged L7 predicate, along
one and the same trajectory, not just of the corresponding counts.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Trajectory

variable {n : Fin 3 → ℕ}


open B1Restrict (oneFlowFields coverFlow)
open B1Bridge
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory

variable [∀ b, NeZero (n b)] {c : Couplings} {q m r : ℝ} {u : SeedPair}
variable {s₀ : State n} {s : ℝ → State n} {b : Sites n → ℝ}

theorem fields :
    OneFlow m r q b s₀ s ↔ oneFlowFields m r q b s₀ s := by
  constructor
  · intro h
    exact ⟨h.start,h.dyn,h.gauss,h.norm,h.energy⟩
  · rintro ⟨hs,hd,hg,hn,he⟩
    exact ⟨hs,hd,hg,hn,he⟩

theorem on_cover (hu : normSq u = 1) :
    coverFlow u m r 0 q b (liftState u s₀) (fun t => liftState u (s t)) ↔
      OneFlow m r q b s₀ s :=
  (B1Restrict.cover_oneFlow_iff hu m r q b s₀ s).trans fields.symm

theorem on_cover_unique (hu : normSq u = 1) (hg : gaussDW q b s₀.1 s₀.2.2 = 0) :
    ∃! s : ℝ → State n, OneFlow m r q b s₀ s ∧
      ∀ y : ℝ → JRState n, coverFlow u m r 0 q b (liftState u s₀) y ↔
        y = fun t => liftState u (s t) := by
  simp_rw [fields]
  exact B1Restrict.plus_global hu m r q b s₀ hg

theorem exact_matching (hu : normSq u = 1) (hq : q ≠ 0) (hY : c.gY = 0)
    (h : OneFlow c.m c.r q b s₀ s) :
    (motion c q (plus u q s) ↔ (∀ t, flux (s t).2.1 = 0) ∧ (c.lam = 0 ∨ c.v^2 = 1)) ∧
    (∀ t, (∀ x, G q (plus u q s t) x = 0) ↔ b = 0) ∧
    (b = 0 → ∀ t, (s t).1 = 0) := by
  have hh := match_background hu hq (fields.mp h)
  exact ⟨match_oneFlow hu hq hY (fields.mp h),hh,fun hb t => pure_zero hu hq t ((hh t).mpr hb)⟩

end SeedCore.V5.B1Trajectory

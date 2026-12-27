import SeedCore.V5.YangMills.B1Cap

import SeedCore.V5.YangMills.B1RestrictBalanced
import SeedCore.V5.YangMills.B1RestrictCoherent
import SeedCore.V5.YangMills.B1RestrictCubeFlow
import SeedCore.V5.YangMills.B1RestrictDelay
import SeedCore.V5.YangMills.B1RestrictEstimate
import SeedCore.V5.YangMills.B1RestrictFieldCauchy
import SeedCore.V5.YangMills.B1RestrictFramed
import SeedCore.V5.YangMills.B1RestrictPrincipalFlow
import SeedCore.V5.YangMills.B1RestrictTopological
import SeedCore.V5.YangMills.B1RestrictUnbounded
import SeedCore.V5.Yukawa.B2Scalar

/-!
# Dynamic SU(2) with adjoint Higgs and JR

B1YM.full_dynamics and B1Bridge.full_charged construct the Hamiltonian flow.
B1Bridge.no_unconditional_reduction exhibits a constrained stationary solution
for which even changing the real lift cannot give Maxwell. B1Cap.exact_reduction
uses a different magnetic energy. B2Scalar supplies the scalar Yukawa interaction.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.B1Bridge
open SeedCore.V5.B1Restrict (currentAligned scalarBalanced)

namespace SeedCore.V5.DynamicSU2YMH

/-- Solve at the same initial data, and decide exactly when the two paths coincide.
The Wilson dynamics is unrestricted. In particular we do not constrain it to the axis. -/
theorem comparison {n : Fin 3 → ℕ} [∀ b, NeZero (n b)] {c : Couplings} {q : ℝ} {u : SeedPair}
    {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}
    (hu : normSq u = 1) (hq : q ≠ 0) (hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ A E) :
    let s := axisState u q (Ψ 0) (A 0) (E 0)
    ∃! z : ℝ → Phase n, z 0 = s ∧ motion c q z ∧
      (∀ t, Hq c q (z t) = Hq c q s) ∧ (∀ t, number (z t).1.2.2 = number s.1.2.2) ∧
      (∀ t x, G q (z t) x = G q s x) ∧
      (∀ g : Gauge n, motion c q (fun t => gauge g (z t))) ∧
      (z = axisPath u q Ψ A E ↔ (∀ t, flux (A t) = 0) ∧
        (∀ t, currentAligned u c.r (embed u q (A t)) (Ψ t)) ∧
        ∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t)) := by
  intro s
  obtain ⟨z,hz,hm,hunique,he,hn,hg,hc⟩ :=
    full_charged hq c 0 s (axis_physical hu _ _ _ _)
  exact ⟨z,⟨hz,hm,he,hn,hg,hc,match_full hu hq hd hm hz⟩,fun y hy => hunique y hy.1 hy.2.1⟩

end SeedCore.V5.DynamicSU2YMH

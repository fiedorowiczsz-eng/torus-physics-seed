import SeedCore.V5.YangMills.B1GeneralFlow
import SeedCore.V5.YangMills.B1Trajectory
import SeedCore.V5.YangMills.B1RestrictCapGlobal

/-!
The capped trace action is a different physical model from Wilson.
It agrees with the real magnetic energy on the branch |q F| ≤ π/2.
No axial restriction is made in its global dynamics theorem.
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

namespace SeedCore.V5.B1Cap

variable {n : Fin 3 → ℕ}

open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L7_OneFlowTrajectory
open B1Restrict (capEnergy halfBranch currentAligned scalarBalanced capSmall plusConstraint
  chargeLayer layerBackground)
open B1Bridge (G plus axisPath axisState axis_physical match_background)
open B1General (motion total regular_cap invariant_cap)
variable [∀ b, NeZero (n b)] {c : Couplings} {q : ℝ} {u : SeedPair}
variable {s : ℝ → State n} {s₀ : State n} {b : Sites n → ℝ}

theorem global (hq : q ≠ 0) (c : Couplings) (t₀ : ℝ) (s : Phase n) (hs : Physical s) :
    ∃ z : ℝ → Phase n, z t₀ = s ∧ motion c (capEnergy q) q z ∧
      (∀ y : ℝ → Phase n, y t₀ = s → motion c (capEnergy q) q y → y = z) ∧
      (∀ t, total c (capEnergy q) (z t) = total c (capEnergy q) s) ∧
      (∀ t, number (z t).1.2.2 = number s.1.2.2) ∧
      (∀ t x, G q (z t) x = G q s x) ∧
      (∀ g : Gauge n, motion c (capEnergy q) q (fun t => gauge g (z t))) :=
  B1General.full_dynamics (regular_cap q) (invariant_cap q) hq c t₀ s hs

theorem embedded_iff (hu : normSq u = 1) (hq : q ≠ 0)
    {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n} (hc : Continuous A)
    (h : motion c (capEnergy q) q (axisPath u q Ψ A E)) :
    embeddedJRMaxwell u c.m c.r c.gY q Ψ A E ↔ ∀ t, halfBranch q (A t) :=
  B1Restrict.cap_reduce_iff hu hq hc h

theorem match_full (hu : normSq u = 1) (hq : q ≠ 0)
    {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}
    (hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ A E)
    {z : ℝ → Phase n} (hz : motion c (capEnergy q) q z) (hi : z 0 = axisState u q (Ψ 0) (A 0) (E 0)) :
    z = axisPath u q Ψ A E ↔ (∀ t, halfBranch q (A t)) ∧
      (∀ t, currentAligned u c.r (embed u q (A t)) (Ψ t)) ∧
        ∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t) := by
  have hh : motion c (capEnergy q) q (axisPath u q Ψ A E) ↔ _ :=
    B1Restrict.cap_lift_iff (lam := c.lam) (v := c.v) hu hq hd
  refine Iff.trans ?_ hh
  refine ⟨fun h => h ▸ hz,fun h => ?_⟩
  exact (B1General.global (regular_cap q) hq c 0 _
    (axis_physical hu q (Ψ 0) (A 0) (E 0))).unique ⟨hi,hz⟩ ⟨rfl,h⟩

theorem oneFlow_iff (hu : normSq u = 1) (hq : q ≠ 0) (hY : c.gY = 0)
    (h : OneFlow c.m c.r q b s₀ s) :
    motion c (capEnergy q) q (plus u q s) ↔
      (∀ t, halfBranch q (s t).2.1) ∧ (c.lam = 0 ∨ c.v^2 = 1) := by
  change B1Restrict.capCanonical u c.lam c.v c.m c.r c.gY q (fun t => join u 0 (s t).1)
    (fun t => (s t).2.1) (fun t => (s t).2.2) ↔ _
  rw [hY]
  exact B1Restrict.cap_oneFlow_iff hu hq (B1Trajectory.fields.mp h) c.lam c.v

theorem exact_reduction (hu : normSq u = 1) (hq : q ≠ 0) (hY : c.gY = 0)
    (hv : c.lam = 0 ∨ c.v^2 = 1) (hs : capSmall u c.m c.r 0 q (liftState u s₀))
    (hf : OneFlow c.m c.r q b s₀ s) (z : ℝ → Phase n) :
    (z 0 = plus u q s 0 ∧ motion c (capEnergy q) q z ↔ z = plus u q s) ∧
    (∀ t, plusConstraint u q b (s t)) ∧ (∀ t, (∀ x, G q (plus u q s t) x = 0) ↔ b = 0) := by
  have h := B1Trajectory.fields.mp hf
  have hh := B1Restrict.cap_oneFlow_small hu hq hv hs h
  have hm := (oneFlow_iff hu hq hY hf).mpr ((B1Restrict.cap_oneFlow_iff hu hq h _ _).mp hh)
  refine ⟨⟨fun hz => ?_,fun hz => hz.symm ▸ And.intro rfl hm⟩,
    B1Restrict.oneFlow_constraints hu hq h,match_background hu hq h⟩
  exact (B1General.global (regular_cap q) hq c 0 (plus u q s 0)
    (axis_physical hu _ _ _ _)).unique hz ⟨rfl,hm⟩

end SeedCore.V5.B1Cap

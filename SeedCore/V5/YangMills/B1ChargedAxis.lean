import SeedCore.V5.YangMills.B1Charged
import SeedCore.V5.YangMills.B1RestrictCentre
import SeedCore.V5.YangMills.B1RestrictCriterion

/-!
Comparison for arbitrary nonzero q. The negative result already holds on
actual global Gauss-constrained solutions and for every choice of a
real lift. We separate it from the additional scalar and color tests.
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

namespace SeedCore.V5.B1Bridge

variable {n : Fin 3 → ℕ}


open B1Restrict (oneFlowFields axisCanonical currentAligned scalarBalanced)
open SeedCore.L4_DiracWilsonWellPosed (State)

variable [∀ b, NeZero (n b)] {c : Couplings} {q : ℝ} {u : SeedPair}
variable {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

theorem axis_motion :
    motion c q (axisPath u q Ψ A E) ↔
      axisCanonical u c.lam c.v c.m c.r c.gY q Ψ A E := Iff.rfl

theorem simultaneous (hu : normSq u = 1) (hq : q ≠ 0)
    (hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ A E) :
    motion c q (axisPath u q Ψ A E) ↔
      (∀ t, flux (A t) = 0) ∧ (∀ t, currentAligned u c.r (embed u q (A t)) (Ψ t)) ∧
        ∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t) :=
  B1Restrict.lift_iff hu hq hd

theorem exact_reduction (hu : normSq u = 1) (hq : q ≠ 0) (hc : Continuous A)
    (h : motion c q (axisPath u q Ψ A E)) :
    embeddedJRMaxwell u c.m c.r c.gY q Ψ A E ↔ ∀ t, flux (A t) = 0 :=
  B1Restrict.reduce_iff hu hq hc h

theorem match_full (hu : normSq u = 1) (hq : q ≠ 0)
    (hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ A E)
    {z : ℝ → Phase n} (hz : motion c q z) (hi : z 0 = axisState u q (Ψ 0) (A 0) (E 0)) :
    z = axisPath u q Ψ A E ↔
      (∀ t, flux (A t) = 0) ∧ (∀ t, currentAligned u c.r (embed u q (A t)) (Ψ t)) ∧
        ∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t) := by
  rw [← simultaneous hu hq hd]
  refine ⟨fun h => h ▸ hz,fun h => ?_⟩
  exact (global hq c 0 _ (axis_physical hu q (Ψ 0) (A 0) (E 0))).unique ⟨hi,hz⟩ ⟨rfl,h⟩

theorem match_oneFlow (hu : normSq u = 1) (hq : q ≠ 0) {s₀ : State n}
    {s : ℝ → State n} {b : Sites n → ℝ} (hY : c.gY = 0) (h : oneFlowFields c.m c.r q b s₀ s) :
    motion c q (plus u q s) ↔ (∀ t, flux (s t).2.1 = 0) ∧ (c.lam = 0 ∨ c.v^2 = 1) := by
  rw [plus,axis_motion,hY]
  exact B1Restrict.oneFlow_canonical_iff hu hq h c.lam c.v

theorem match_background (hu : normSq u = 1) (hq : q ≠ 0) {s₀ : State n}
    {s : ℝ → State n} {b : Sites n → ℝ} (h : oneFlowFields c.m c.r q b s₀ s) (t : ℝ) :
    (∀ x, G q (plus u q s t) x = 0) ↔ b = 0 := by
  rw [G_iff (q := q) (plus u q s t) (axis_physical hu q _ _ _)]
  have he : B1Restrict.axisSite (n := n) u 0 = 0 := by funext x; simp [B1Restrict.axisSite]
  have hw := B1Restrict.oneFlow_background_iff hu hq h 0 t
  unfold B1Restrict.plusConstraint at hw
  rw [he,eq_comm (a := (0 : Sites n → ℝ))] at hw
  exact hw

theorem pure_zero (hu : normSq u = 1) (hq : q ≠ 0) {s : ℝ → State n} (t : ℝ)
    (h : ∀ x, G q (plus u q s t) x = 0) : (s t).1 = 0 :=
  B1Restrict.gauss_pure_no_background hu hq _ _ _
    ((G_iff _ (axis_physical hu q _ _ _)).mp h)

theorem no_unconditional_reduction (hu : normSq u = 1) (hq : q ≠ 0)
    {b : Fin 3} (hb : 1 < n b) (c : Couplings) (hv : c.v = 1) :
    ∃ T : LinkArray n, (∃ i, plaquette (embed u q T) i b 0 = -1) ∧
      (∃! z : ℝ → Phase n, z 0 = axisState u q 0 T 0 ∧ motion c q z) ∧
      motion c q (fun _ => axisState u q 0 T 0) ∧ (∀ x, G q (axisState u q 0 T 0) x = 0) ∧
      ¬∃ A : ℝ → LinkArray n, embed u q (A 0) = embed u q T ∧
        embeddedJRMaxwell u c.m c.r c.gY q 0 A 0 := by
  obtain ⟨T,ht,hm,hg,hn⟩ := B1Restrict.centre_counterexample hu hq hb c.lam c.m c.r c.gY
  refine ⟨T,ht,global hq c 0 _ (axis_physical hu q _ _ _),?_,?_,hn⟩
  · change axisCanonical u c.lam c.v c.m c.r c.gY q 0 (fun _ => T) 0
    rw [hv]
    exact hm
  · apply (G_iff _ (axis_physical hu q _ _ _)).mpr
    have hz : B1Restrict.axisLinks (n := n) u 0 = 0 := by
      funext a x
      simp [B1Restrict.axisLinks,B1Restrict.axisSite]
    change B1Restrict.gaussLaw q 0 (embed u q T) (B1Restrict.axisLinks u 0)
      (B1Restrict.constantHiggs u) 0 0
    rwa [hz]

end SeedCore.V5.B1Bridge

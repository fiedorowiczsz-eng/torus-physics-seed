import SeedCore.V5.YangMills.B1Equivalent
import SeedCore.V5.YangMills.B1YMFlow
import SeedCore.V5.YangMills.B1RestrictPlus

/-!
Test the original Maxwell equations on solutions of the full ODE.
The compact Hamiltonian is fixed here. No restriction is imposed on the
other initial data of the ODE. Flatness of the real cochain, transverse
color balance and the scalar force are distinct tests.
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


open SeedCore.L4_DiracWilsonWellPosed (State)

variable [∀ a, NeZero (n a)] {u : SeedPair}

theorem canonical_Cauchy (c : Couplings) (t₀ : ℝ) (s : Phase n) (h : Physical s) :
    ∃! z : ℝ → Phase n, z t₀ = s ∧ describes c z := by
  obtain ⟨z,hz,he,huniq,hp,_⟩ := full_dynamics c t₀ s h
  exact ⟨z,⟨hz,strong_weak hp he⟩,fun y hy => huniq y hy.1 (weak_strong hy.2)⟩

def axisState (u : SeedPair) (q : ℝ) (Ψ : DoubletField n) (A E : LinkArray n) : Phase n :=
  ((embed u q A,fun _ => fromSeed u,Ψ),
    (fun a x => ⟨_,B1Restrict.axisSite_alg u (E a) x⟩),0)

def axisPath (u : SeedPair) (q : ℝ) (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) :=
  fun t => axisState u q (Ψ t) (A t) (E t)

omit [∀ a, NeZero (n a)] in
theorem axis_physical (hu : normSq u = 1) (q : ℝ) (Ψ : DoubletField n) (A E : LinkArray n) :
    Physical (axisState u q Ψ A E) := fun a x => (embed_stabilizes hu q A a x).1

variable {c : Couplings} {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

theorem axis_iff (hu : normSq u = 1) :
    Evolves c (axisPath u 1 Ψ A E) ↔
      B1Restrict.axisCanonical u c.lam c.v c.m c.r c.gY 1 Ψ A E :=
  ⟨fun h => strong_weak (z := axisPath u 1 Ψ A E) (fun _ => axis_physical hu _ _ _ _) h,
    fun h => weak_strong (z := axisPath u 1 Ψ A E) h⟩

theorem lift_iff (hu : normSq u = 1) (h : embeddedJRMaxwell u c.m c.r c.gY 1 Ψ A E) :
    Evolves c (axisPath u 1 Ψ A E) ↔
      (∀ t, flux (A t) = 0) ∧
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (Ψ t)) ∧
      ∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (Ψ t) :=
  (axis_iff hu).trans (B1Restrict.lift_iff hu one_ne_zero h)

theorem reduce_iff (hu : normSq u = 1) (hc : Continuous A) (h : Evolves c (axisPath u 1 Ψ A E)) :
    embeddedJRMaxwell u c.m c.r c.gY 1 Ψ A E ↔ ∀ t, flux (A t) = 0 :=
  B1Restrict.reduce_iff hu one_ne_zero hc ((axis_iff hu).mp h)

def plus (u : SeedPair) (q : ℝ) (s : ℝ → State n) :=
  axisPath u q (fun t => join u 0 (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2)

theorem oneFlow_iff (hu : normSq u = 1) {s₀ : State n} {s : ℝ → State n} {b : Sites n → ℝ}
    (hY : c.gY = 0) (h : B1Restrict.oneFlowFields c.m c.r 1 b s₀ s) :
    Evolves c (plus u 1 s) ↔ (∀ t, flux (s t).2.1 = 0) ∧ (c.lam = 0 ∨ c.v^2 = 1) := by
  rw [plus,axis_iff hu,hY]
  exact B1Restrict.oneFlow_canonical_iff hu one_ne_zero h c.lam c.v

/-- Equality of entire paths with the global initial value solution. -/
theorem same_solution (hu : normSq u = 1) (h : embeddedJRMaxwell u c.m c.r c.gY 1 Ψ A E)
    {z : ℝ → Phase n} (hz : Evolves c z) (hi : z 0 = axisState u 1 (Ψ 0) (A 0) (E 0)) :
    z = axisPath u 1 Ψ A E ↔
      (∀ t, flux (A t) = 0) ∧
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (Ψ t)) ∧
      ∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (Ψ t) := by
  rw [← lift_iff hu h]
  refine ⟨fun he => he ▸ hz, fun he => ?_⟩
  exact (global_Cauchy c _ (axis_physical hu 1 (Ψ 0) (A 0) (E 0))).unique ⟨hi,hz⟩ ⟨rfl,he⟩

end SeedCore.V5.B1Bridge

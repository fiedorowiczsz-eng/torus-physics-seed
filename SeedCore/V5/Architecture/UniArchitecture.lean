import SeedCore.V5.LiePotential.UniCoverBarrier
import SeedCore.V5.LiePotential.LieAAxisHamilton
import SeedCore.V5.LiePotential.LieAGauss
import SeedCore.V5.FaceFlux.UniFaceGlobal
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

namespace SeedCore.V5.Geometry

open SeedCore.V5.BchA (Lifts)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ} {a b : Fin 3}

open SeedCore.V5.B1YM.Tilt (axisX axisZ)
open Filter hiding pi join
open Topology

/-- Kinematics and dynamics in I: separating the intrinsic Abelian
sector from an action on all Lie-algebra configurations. -/
structure AlgebraReport (c : Couplings) (q : ℝ) (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : Prop where
  global : ∀ s : LieA.Space n, ∃! z : ℝ → LieA.Space n, z 0 = s ∧ LieA.Dynamics c q z
  preserved : ∀ (s : LieA.Space n) t,
    LieA.energy c q (LieA.orbit c q s t) = LieA.energy c q s ∧
    number (LieA.orbit c q s t).1.2 = number s.1.2 ∧
    LieA.spinNorm (LieA.orbit c q s t).1.2 = LieA.spinNorm s.1.2
  intrinsic : ∀ u, normSq u = 1 → ∀ s : JRState n,
    ∃! z : ℝ → JRState n, z 0 = s ∧ LieA.Reduced c u q z
  residual : ∀ u, normSq u = 1 → ∀ z : ℝ → JRState n, LieA.Reduced c u q z →
    (∀ h, LieA.Reduced c u q (fun t => LieA.axisGauge u q h (z t))) ∧
    ∀ bg t v, jrGauss u q bg (z t) = jrGauss u q bg (z v)
  only_constant : q ≠ 0 → ∀ a b, a ≠ b → 1 < n a → 1 < n b → ∀ g : Gauge n,
    (Invariant c q g ↔ ∀ x, g.val x = g.val 0)
  no_action : q ≠ 0 → ∀ b, 1 < n b → ¬ ∀ g : Gauge n,
    ∃ F : Electric n → Electric n, Function.Injective F ∧ ∀ A, Lifts q g A (F A)

theorem algebra_report (c : Couplings) (q : ℝ) : AlgebraReport c q n :=
  ⟨LieA.global_unique c q,LieA.orbit_invariants c q,fun _ hu => LieA.reduced_global hu c q,
    fun _ hu _ hz => ⟨hz.gauge hu,hz.gauss hu⟩,
    fun hq _ _ hab ha hb => full_iff_constant hq hab ha hb c,
    fun hq _ hb => BchA.no_action_on_potentials hq hb⟩

/-- The obstructions in II concern the stated curl and standard
unconstrained face variables, with neither a second momentum for B nor a
consistency equation. Their individual hypotheses are retained. -/
structure FaceReport (c : Couplings) (r : FaceB.Side) (n : Fin 3 → ℕ)
    [∀ a, NeZero (n a)] : Prop where
  global : ∀ s : FaceB.Extended n, Physical s.1 →
    ∃! z : ℝ → FaceB.Extended n, z 0 = s ∧ FaceB.Solves r c z
  differential : ∀ z : ℝ → FaceB.Extended n, FaceB.Solves r c z → Physical (z 0).1 →
    ∀ t x, HasDerivAt (fun v => gauss (z v).1 x) (FaceB.source r (z t).1.1.1 (z t).2 x).val t
  failure : ∀ x : Sites n, ∃ z : ℝ → FaceB.Extended n, z 0 = FaceB.datum x ∧
    FaceB.Equations r c z ∧ GaussLaw (z 0).1 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), gauss (z t).1 x ≠ 0
  correction : ¬∃ R : FaceB.Correction n, Differentiable ℝ R ∧
    (∀ z : ℝ → FaceB.Extended n, FaceB.Equations r c z → Physical (z 0).1 →
      (∀ y, FaceB.corrected R (z 0) y = 0) → ∀ t y, FaceB.corrected R (z t) y = 0)
  jacobi : ∀ i (x : Sites n), after (JacB.crossDir (side r) i) x ≠ x → ∀ s : JacB.State n,
    JacB.jacobiator (JacB.candidate (side r) (-1)) (JacB.magnetic i x JacB.transverse)
      (JacB.atom (side r) i x axisX) (JacB.atom (side r) i x axisZ) s =
        -(JacB.orientation (side r) * 4)

theorem face_report (c : Couplings) (r : FaceB.Side) : FaceReport c r n := by
  refine ⟨FaceB.global_Cauchy r c,fun _ hz => hz.gauss_rate,?_,
    FaceB.no_corrected_constraint r c (0 : Sites n),?_⟩
  · intro x
    obtain ⟨z,hi,he,hg,ht,_⟩ := FaceB.obstruction r c x
    exact ⟨z,hi,he,hg,ht⟩
  · intro i x hx s
    rw [JacB.candidate_jacobiator _ _ hx,neg_one_mul]

end SeedCore.V5.Geometry

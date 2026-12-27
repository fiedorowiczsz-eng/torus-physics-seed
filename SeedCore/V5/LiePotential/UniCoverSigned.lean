import SeedCore.V5.LiePotential.UniCoverBarrier
import SeedCore.V5.LiePotential.BchAOrthogonalRange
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

open BchA (Lifts)
open BchA.Orthogonal (frames)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ}

/-- The sign convention U = exp(-i q A) on every link, for any real q. -/
theorem signed_transport (q : ℝ) (A : Color) :
    LieA.transport (-q) A = NormedSpace.exp (((-Complex.I) * (q : ℂ)) • A.val) := by
  rw [exponential,BchA.link,Complex.ofReal_neg,neg_mul,neg_mul,mul_comm (q : ℂ)]

/-- All possible changes in the *full* energy, keeping the transformed
electric momenta, the Higgs and the matter of the initial state.
The logarithms may be chosen nonlocally and depend on every component. -/
def costs (c : Couplings) (q : ℝ) (s : LieA.Space n) : Set ℝ :=
  {r | ∃ A : Electric n, Lifts (-q) (frames n) s.1.1.1 A ∧
    q^2 * (LieA.energy c (-q) (candidate (-q) (frames n) s A) -
      LieA.energy c (-q) s) = r}

theorem signed_costs (ha : 1 < n 0) (hb : 1 < n 1) (hq : q ≠ 0) (c : Couplings)
    (s : LieA.Space n) (hs : s.1.1.1 = 0) :
    costs c q s = Set.Ici (3 * (n 2 : ℝ) * Real.pi^2 / 2) := by
  change costs c q s = Set.Ici (BchA.Orthogonal.minimumCost n)
  rw [← BchA.Orthogonal.spectrum ha hb (neg_ne_zero.mpr hq)]
  have he : BchA.energy s.1.1.1 = 0 := by
    rw [hs]
    exact (BchA.energy_zero_iff _).mpr (by intros; simp [BchA.curl])
  ext r
  constructor
  · rintro ⟨A,hA,h⟩
    rw [difference _ _ _ _ hA,he,sub_zero] at h
    exact ⟨A,hs ▸ hA,by rw [neg_sq]; exact h⟩
  · rintro ⟨A,hA,h⟩
    have hg : Lifts (-q) (frames n) s.1.1.1 A := by rw [hs]; exact hA
    refine ⟨A,hg,?_⟩
    rw [difference _ _ _ _ hg,he,sub_zero]
    rwa [neg_sq] at h

theorem cube_full_costs (hq : q ≠ 0) (c : Couplings)
    (s : LieA.Space (fun _ => 2)) (hs : s.1.1.1 = 0) :
    costs c q s = Set.Ici (3 * Real.pi^2) := by
  rw [signed_costs (by decide) (by decide) hq c s hs]
  congr 1
  norm_num
  ring

end SeedCore.V5.Geometry

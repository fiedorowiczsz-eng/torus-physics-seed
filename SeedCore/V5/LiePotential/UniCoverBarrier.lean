import SeedCore.V5.LiePotential.UniCoverIdentity
import SeedCore.V5.LiePotential.BchAPlate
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

def Invariant (c : Couplings) (q : ℝ) (g : Gauge n) : Prop :=
  ∀ s : LieA.Space n, ∃ B, Lifts q g s.1.1.1 B ∧
    LieA.energy c q (candidate q g s B) = LieA.energy c q s

theorem iff_curl (c : Couplings) (q : ℝ) (g : Gauge n) :
    Invariant c q g ↔ BchA.Preserves q g := by
  constructor
  · intro h A
    let s : LieA.Space n := LieA.state A 0 0 0 0
    obtain ⟨B,hb,he⟩ := h s
    exact ⟨B,hb,sub_eq_zero.mp ((difference c g s B hb).symm.trans (sub_eq_zero.mpr he))⟩
  · intro h s
    obtain ⟨B,hb,he⟩ := h s.1.1.1
    exact ⟨B,hb,sub_eq_zero.mp ((difference c g s B hb).trans (sub_eq_zero.mpr he))⟩

/-- On a torus with at least two active directions, the only such
symmetries of the unrestricted Lie-algebra energy are constant gauges. -/
theorem full_iff_constant (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (c : Couplings) (g : Gauge n) :
    Invariant c q g ↔ ∀ x, g.val x = g.val 0 :=
  (iff_curl _ _ _).trans (BchA.preserves_two_axes hq hab ha hb g)

/-- Not just a violation in a selected logarithm sheet: every lift
increases the full energy, even for arbitrary matter and momenta at A=0. -/
theorem pure_gap (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    {t : ℝ} (ht : 0 < t) (hp : t < Real.pi/2) (c : Couplings)
    (s : LieA.Space n) (hs : s.1.1.1 = 0) :
    let g : Gauge n := BchA.plateGauge a b t
    (∃ B, Lifts q g s.1.1.1 B) ∧ ∀ B, Lifts q g s.1.1.1 B →
      (∀ i j x, plaquette (LieA.links q B) i j x = 1) ∧
      LieA.fieldFlux B a b 0 ≠ 0 ∧
      LieA.energy c q s < LieA.energy c q (candidate q g s B) := by
  dsimp only
  obtain ⟨he,hg⟩ := BchA.pure_gauge_gap hab ha hb ht hp hq
  refine ⟨hs.symm ▸ he,fun B hB => ?_⟩
  obtain ⟨hP,hF,hE⟩ := hg B (hs ▸ hB)
  refine ⟨by rw [links]; exact hP,hF,?_⟩
  have h₀ : BchA.energy (0 : Electric n) = 0 :=
    (BchA.energy_zero_iff _).mpr (by intros; simp [BchA.curl])
  rw [← sub_pos,difference _ _ _ _ hB,hs,h₀,sub_zero]
  exact hE

end SeedCore.V5.Geometry

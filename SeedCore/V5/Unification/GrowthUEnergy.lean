import SeedCore.V5.Unification.GrowthUMatter
import SeedCore.V5.Unification.GrowthUMaxwell

/-!
Static estimates on a joint sublevel of the Hamiltonian and the weighted
particle count.  No sign hypothesis on the fermion energy is used.
-/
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
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Nonnegative part of the Hamiltonian. -/
def positivePart (d : Model ι) (s : World n ι) : ℝ :=
  kinetic s.2.1 + emEnergy s.1.2.1 s.2.2 + bosonic d.c (bare s.1)

theorem energy_sum (d : Model ι) (s : World n ι) :
    energy d s = positivePart d s + d.weight * ∑ i, matterTerm d s.1 i := by
  unfold energy positivePart vEnergy
  ring

omit [Fintype ι] in
theorem positive_control (d : Model ι) (s : World n ι) (hu : valid s) :
    ‖s.2‖ ^ 2 + 2 * ‖flux s.1.2.1‖ ^ 2 + 4 * quartic d.c s.1.1.2 ≤
      4 * positivePart d s := by
  have hw := wilson_nonneg (unitary_links hu)
  have hg := spatial_nonneg s.1.1.1 s.1.1.2
  unfold positivePart bosonic bare
  linarith [momenta_flux s]

theorem sublevel_estimate (d : Model ι) (N H : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : World n ι, valid s → particles d s ≤ N → energy d s ≤ H →
      positivePart d s ≤ H + B * (2 * ‖s.1.1.2‖ + 3) ∧
      |d.weight * ∑ i, matterTerm d s.1 i| ≤ B * (2 * ‖s.1.1.2‖ + 3) := by
  obtain ⟨B,hB,h⟩ := matter_control (n := n) d (Real.sqrt (N / d.weight))
  refine ⟨B,hB,?_⟩
  intro s hu hn he
  have hm := h s hu (spinor_bound d s hn)
  rw [energy_sum] at he
  exact ⟨by linarith [(abs_le.mp hm).1],hm⟩

/-- This estimate retains the square on both momenta and on the flux,
and it remains valid at zero quartic coupling. -/
theorem square_growth (d : Model ι) (N H : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : World n ι, valid s → particles d s ≤ N → energy d s ≤ H →
      ‖s.2‖ ^ 2 + 2 * ‖flux s.1.2.1‖ ^ 2 + 4 * quartic d.c s.1.1.2 ≤
        4 * (H + B * (2 * ‖s.1.1.2‖ + 3)) := by
  obtain ⟨B,hB,h⟩ := sublevel_estimate (n := n) d N H
  exact ⟨B,hB,fun s hu hn he => (positive_control d s hu).trans
    (mul_le_mul_of_nonneg_left (h s hu hn he).1 (by norm_num))⟩

/-- Affine majorant for the derivative of (Φ,A) used in the Picard argument. -/
theorem momentum_growth (d : Model ι) (N H : ℝ) :
    ∃ C D : ℝ, 0 ≤ C ∧ ∀ s : World n ι, valid s → particles d s ≤ N → energy d s ≤ H →
      ‖s.2‖ ≤ C * ‖s.1.1.2‖ + D := by
  obtain ⟨B,hB,h⟩ := square_growth (n := n) d N H
  refine ⟨4*B, 2*H + 6*B + 1, by positivity, ?_⟩
  intro s hu hn he
  linarith [h s hu hn he, sq_nonneg ‖flux s.1.2.1‖, quartic_nonneg d.c s.1.1.2,
    sq_nonneg (‖s.2‖ - 1)]

end SeedCore.V5.GrowthU

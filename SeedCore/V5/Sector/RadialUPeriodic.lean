import SeedCore.V5.Sector.RadialUQuartic

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! Existence of a full homogeneous oscillation for independently chosen
positive λ, nonzero signed gY and arbitrary real q,r. The positive Higgs
range is exact. The period applies to the Higgs pair, not to the phases. -/

namespace Quartic

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode}

/-- An explicit choice of the common matter density leads to the same
positive forcing 9λ/8 for either sign of gY. The radius starts at 1 with
zero velocity, reaches 1/2 with zero velocity, then returns periodically. -/
theorem periodic_solution (hm : b = .scalar ∨ c.m = 0)
    (hl : 0 < c.lam) (hg : c.gY ≠ 0) (hv : c.v ^ 2 = 1) (q : ℝ) :
    ∃ (P D : ℝ → DiracField n) (h v : ℝ → ℝ),
      LocalSystem (quartet c b q)
        (fun t => lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t)) ∧
      h 0 = 1 ∧ v 0 = 0 ∧
      (∀ t, 1 / 2 ≤ h t ∧ h t ≤ 1) ∧
      (∀ t, Law (quartet c b q) (lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t))) ∧
      (∀ t x, diracInner (P t x) (D t x) = 0 ∧
        diracDensity (P t x) = 9 * c.lam / (16 * |c.gY|) ∧
        diracDensity (D t x) = diracDensity (P t x) ∧ 0 < diracDensity (P t x) ∧
        source c b (P t x) (D t x) = 9 * c.lam / 8 ∧ 0 < source c b (P t x) (D t x)) ∧
      ∃ T, 0 < T ∧ 3 * Real.sqrt (c.lam / 8) * T ≤ 2 * Real.pi ∧
        2 * Real.pi ≤ 6 * Real.sqrt (c.lam / 8) * T ∧
        (∀ t, h (t + T) = h t ∧ v (t + T) = v t) ∧
        ∃ s, 0 < s ∧ s < T ∧ h s = 1 / 2 ∧ v s = 0 := by
  let k := Real.sqrt (c.lam / 8)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hsq : k ^ 2 = c.lam / 8 := Real.sq_sqrt (by positivity)
  have hl' : c.lam = 8 * k ^ 2 := by rw [hsq]; ring
  obtain ⟨z⟩ := orbit_exists hk
  obtain ⟨σ,a,hσ,ha,hf,hd⟩ := tune_amplitude hg hk
  refine ⟨up z c b σ a, down z c b σ a, z.radius, z.velocity,
    z.solution hm hl' hv hσ hf q, z.initial.1, z.initial.2, fun t => value_range (z.angle t),
    fun t => (z.neutral (n := n) c b hσ a q t).1, ?_, z.cycle hk⟩
  intro t x
  obtain ⟨ho,hp,hn,hs⟩ := (z.neutral (n := n) c b hσ a q t).2 x
  refine ⟨ho, ?_, hn.trans hp.symm, ?_, ?_, ?_⟩
  · rw [hp, hd, hsq]
    ring
  · rw [hp]
    positivity
  · rw [hs, hf, hsq]
    ring
  · rw [hs, hf]
    positivity

end Quartic

end SeedCore.V5.RadialU

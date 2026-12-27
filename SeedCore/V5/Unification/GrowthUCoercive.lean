import SeedCore.V5.Unification.GrowthUEnergy
import SeedCore.V5.Unification.GrowthUValidity
import SeedCore.V5.YangMills.B1YMCoercive

/-!
For positive λ a linear Yukawa contribution is absorbed into the quartic
term.  A lower bound holds on a particle sublevel, even before imposing
an energy ceiling.  The unbounded potential A is deliberately absent.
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

private theorem absorb_linear {l B x : ℝ} (hl : 0 < l) :
    12*B*x ≤ l*x^2 + 36*B^2/l := by
  field_simp
  linarith [sq_nonneg (l*x - 6*B)]

/-- A coercive inequality on the controlled variables, without fixing
the energy. Even the absolute matter contribution is paid for. -/
theorem coercive (d : Model ι) (hl : 0 < d.c.lam) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : World n ι, valid s → particles d s ≤ N →
      2 * positivePart d s + d.c.lam * ‖s.1.1.2‖ ^ 2 +
        2 * |d.weight * ∑ i, matterTerm d s.1 i| ≤ 4 * energy d s + C := by
  obtain ⟨B,hB,h⟩ := matter_control (n := n) d (Real.sqrt (N / d.weight))
  refine ⟨2*d.c.lam*(2*d.c.v^2+1) + 36*B^2/d.c.lam + 18*B, by positivity, ?_⟩
  intro s hu hn
  have hm := h s hu (spinor_bound d s hn)
  have hp := positive_control d s hu
  have hq := quartic_control d.c s.1.1.2
  have hy := absorb_linear (B := B) (x := ‖s.1.1.2‖) hl
  rw [energy_sum]
  linarith only [hm, hp, hq, hy, sq_nonneg ‖s.2‖, sq_nonneg ‖flux s.1.2.1‖,
    neg_le_abs (d.weight * ∑ i, matterTerm d s.1 i)]

/-- All configuration variables except the abelian potential, both
momentum sectors, the real flux, and each summand of the energy. -/
structure FieldBounds (d : Model ι) (s : World n ι) (R : ℝ) : Prop where
  links : ‖s.1.1.1‖ ≤ 2
  higgs : ‖s.1.1.2‖ ≤ R
  spinors : ‖s.1.2.2‖ ≤ R
  momenta : ‖s.2‖ ≤ R
  fluxes : ‖flux s.1.2.1‖ ≤ R
  maxwell : emEnergy s.1.2.1 s.2.2 ≤ R
  colouredKinetic : kinetic s.2.1 ≤ R
  bosons : bosonic d.c (bare s.1) ≤ R
  fermions : |d.weight * ∑ i, matterTerm d s.1 i| ≤ R

theorem bounded_sublevel (d : Model ι) (hl : 0 < d.c.lam) (N H : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s : World n ι, valid s → particles d s ≤ N → energy d s ≤ H →
      FieldBounds d s R := by
  obtain ⟨C,_,h⟩ := coercive (n := n) d hl N
  let K := 4 * H + C
  let R := max (max (Real.sqrt (N / d.weight)) (Real.sqrt (K / d.c.lam)))
    (max (Real.sqrt (2*K)) K)
  have hnR : Real.sqrt (N / d.weight) ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hφR : Real.sqrt (K / d.c.lam) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hpR : Real.sqrt (2*K) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hKR : K ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,(Real.sqrt_nonneg _).trans hnR,?_⟩
  intro s hu hn he
  have hk : 0 ≤ kinetic s.2.1 := div_nonneg (metric_nonneg _) (by norm_num)
  have hem := em_nonneg s.1.2.1 s.2.2
  have hb : 0 ≤ bosonic d.c (bare s.1) := bosonic_nonneg d.c _ (unitary_links hu)
  have hp : 0 ≤ positivePart d s := add_nonneg (add_nonneg hk hem) hb
  have h0 := mul_nonneg hl.le (sq_nonneg ‖s.1.1.2‖)
  have ha := abs_nonneg (d.weight * ∑ i, matterTerm d s.1 i)
  have hc := (h s hu hn).trans (add_le_add (mul_le_mul_of_nonneg_left he
    (by norm_num : (0 : ℝ) ≤ 4)) le_rfl)
  have h1 : 2 * positivePart d s ≤ K := by unfold K; linarith only [hc,h0,ha]
  have h2 : d.c.lam * ‖s.1.1.2‖ ^ 2 ≤ K := by unfold K; linarith only [hc,hp,ha]
  have h3 : |d.weight * ∑ i, matterTerm d s.1 i| ≤ K := by
    unfold K
    linarith only [hc,hp,h0,ha]
  have h4 := positive_control d s hu
  have hq := quartic_nonneg d.c s.1.1.2
  have hm : ‖s.2‖ ^ 2 ≤ 2*K := by linarith only [h1,h4,hq,sq_nonneg ‖flux s.1.2.1‖]
  have hf : ‖flux s.1.2.1‖ ^ 2 ≤ 2*K := by linarith only [h1,h4,hq,sq_nonneg ‖s.2‖,hp]
  have hx : ‖s.1.1.2‖ ^ 2 ≤ K / d.c.lam := by
    rw [le_div_iff₀ hl, mul_comm]
    exact h2
  have hP : positivePart d s ≤ R := (show positivePart d s ≤ K by linarith only [h1,hp]).trans hKR
  unfold positivePart at hP
  exact ⟨links_bound (unitary_links hu),
    (Real.le_sqrt_of_sq_le hx).trans hφR, (spinor_bound d s hn).trans hnR,
    (Real.le_sqrt_of_sq_le hm).trans hpR, (Real.le_sqrt_of_sq_le hf).trans hpR,
    by linarith only [hP,hk,hb], by linarith only [hP,hem,hb], by linarith only [hP,hk,hem],
    h3.trans hKR⟩

theorem bounded_energy_level (d : Model ι) (hl : 0 < d.c.lam) (N H : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s : World n ι, valid s → particles d s = N → energy d s = H →
      FieldBounds d s R := by
  obtain ⟨R,hR,h⟩ := bounded_sublevel (n := n) d hl N H
  exact ⟨R,hR,fun s hu hn he => h s hu hn.le he.le⟩

variable (d : Model ι)
  (he : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    HasDerivAt (fun u => energy d (z u)) 0 t)
  (hn : ∀ {z : ℝ → World n ι} {t η : ℝ}, HasDerivAt z (η • speed d (z t)) t →
    ∀ i, HasDerivAt (fun u => number ((z u).1.2.2 i)) 0 t)

include he hn in
theorem uniform_fields (hl : 0 < d.c.lam) {z : ℝ → World n ι}
    (hz : Motion d z) (hu : valid (z 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t, FieldBounds d (z t) R := by
  obtain ⟨R,hR,h⟩ := bounded_energy_level (n := n) d hl (particles d (z 0)) (energy d (z 0))
  exact ⟨R,hR,fun t => h _ (motion_valid hz hu t)
    (motion_particles hn hz t 0) (motion_energy he hz t 0)⟩

end SeedCore.V5.GrowthU

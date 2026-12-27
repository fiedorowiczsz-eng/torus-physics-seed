import SeedCore.V5.Witness.UniWitnessBoth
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

namespace SeedCore.V5.Synthesis

open SeedCore.V5.Product SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced halfBranch capEnergy capMagnetic)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding join pi
open Topology
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {u : SeedPair} (hu : normSq u = 1)
  {c : Couplings} {b : Mode} {q v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

/-- The retarded sine kernel in coordinates of the oscillator.
The evaluation time T is fixed, s is the variable to differentiate. -/
def retarded (B V : ℝ → ℝ) (T s : ℝ) :=
  Real.sin (2*(T-s)) * V s + 2 * Real.cos (2*(T-s)) * B s

theorem retarded_rate {B V J : ℝ → ℝ}
    (hB : ∀ s, HasDerivAt B (V s) s)
    (hV : ∀ s, HasDerivAt V (J s - 4 * B s) s) (T s : ℝ) :
    HasDerivAt (retarded B V T) (Real.sin (2*(T-s)) * J s) s := by
  have hh := ((hasDerivAt_id' s).const_sub T).const_mul 2
  have hc := (Real.hasDerivAt_cos (2*(T-s))).comp s hh
  have hs := (Real.hasDerivAt_sin (2*(T-s))).comp s hh
  refine ((hs.mul (hV s)).add ((hc.const_mul 2).mul (hB s))).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem finite_time_bound {B V J : ℝ → ℝ} {M t : ℝ}
    (hB : ∀ s, HasDerivAt B (V s) s)
    (hV : ∀ s, HasDerivAt V (J s - 4 * B s) s) (hJ : ∀ s, |J s| ≤ M)
    (h₀ : B 0 = 0) (ht : 0 < t) :
    |2 * B t - Real.sin (2*t) * V 0| ≤ M * t := by
  have hh := retarded_rate hB hV t
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope (retarded B V t)
    (fun s => Real.sin (2*(t-s)) * J s) ht
    (continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt).continuousOn
    (fun x _ => hh x)
  rw [sub_zero,show retarded B V t 0 = Real.sin (2*t) * V 0 by simp [retarded,h₀],
    show retarded B V t t = 2 * B t by simp [retarded]] at he
  rw [← (eq_div_iff ht.ne').mp he,abs_mul,abs_of_pos ht,abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      ((one_mul _).le.trans (hJ _))) ht.le

/-- All closed windows have length π/3, independently of the size of the kick. -/
def window (k : ℕ) := Set.Icc (pi/12 + k*pi/2) (5*pi/12 + k*pi/2)

def horizon (N : ℕ) : ℝ := (N+1:ℝ) * pi / 2

theorem in_window {k N : ℕ} (hk : k ≤ N) {t : ℝ} (ht : t ∈ window k) :
    0 < t ∧ t ≤ horizon N ∧ (1:ℝ)/2 ≤ (-1:ℝ)^k * Real.sin (2*t) := by
  obtain ⟨ha,hb⟩ := ht
  have hp := Real.pi_pos
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) hp.le
  refine ⟨lt_of_lt_of_le (by positivity) ha,?_,?_⟩
  · unfold horizon
    linarith
  let x := 2*t - k*pi
  have hx : |pi/2 - x| ≤ pi/3 := by
    unfold x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : pi/3 ≤ pi) hx
  rw [Real.cos_pi_div_three,Real.cos_abs,Real.cos_pi_div_two_sub] at he
  rw [show 2*t = x + k*pi by unfold x; ring,Real.sin_add_nat_mul_pi,
    ← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  exact he

end SeedCore.V5.Synthesis

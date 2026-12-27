import SeedCore.V5.Sector.RadialUClock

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

/-! The angular coordinate crosses π and 2π in positive finite time.
Uniqueness for its scalar equation propagates one full turn to a period
of the Higgs pair on the entire real line. -/

namespace Quartic

variable {k : ℝ} (z : Orbit k)

def Orbit.radius (t : ℝ) : ℝ := value (z.angle t)

def Orbit.velocity (t : ℝ) : ℝ := tangentValue k (z.angle t)

theorem Orbit.initial : z.radius 0 = 1 ∧ z.velocity 0 = 0 := by
  norm_num [Orbit.radius, Orbit.velocity, z.start, value, tangentValue]

theorem Orbit.increasing (hk : 0 < k) : StrictMono z.angle := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(z.turn t).deriv]
  exact lt_of_lt_of_le (by positivity) (angular_range hk _).1

theorem Orbit.travel (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    3 * k * t ≤ z.angle t ∧ z.angle t ≤ 6 * k * t := by
  have hc : Continuous z.angle :=
    continuous_iff_continuousAt.mpr fun s => (z.turn s).continuousAt
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope z.angle (fun u => angular k (z.angle u)) ht
    hc.continuousOn (fun u _ => z.turn u)
  rw [z.start, sub_zero, sub_zero] at he
  obtain ⟨hl,hu⟩ := angular_range hk (z.angle s)
  rw [he] at hl hu
  exact ⟨(le_div_iff₀ ht).mp hl, (div_le_iff₀ ht).mp hu⟩

theorem Orbit.reach (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∃ t, 0 < t ∧ z.angle t = a := by
  have ht : 0 < a / (3 * k) := by positivity
  have h := (z.travel hk ht).1
  rw [show 3 * k * (a / (3 * k)) = a by field_simp] at h
  have hc : Continuous z.angle :=
    continuous_iff_continuousAt.mpr fun s => (z.turn s).continuousAt
  obtain ⟨t,hm,he⟩ := intermediate_value_Icc ht.le hc.continuousOn
    (show a ∈ Set.Icc (z.angle 0) (z.angle (a / (3 * k))) from ⟨by rw [z.start]; exact ha.le, h⟩)
  exact ⟨t, lt_of_le_of_ne hm.1 (by intro h₀; rw [← h₀, z.start] at he; exact ha.ne he), he⟩

theorem Orbit.shift {T : ℝ} (hT : z.angle T = 2 * Real.pi) (t : ℝ) :
    z.angle (t + T) = z.angle t + 2 * Real.pi := by
  let f : ℝ → ℝ := fun s => z.angle (s + T)
  let g : ℝ → ℝ := fun s => z.angle s + 2 * Real.pi
  have h₀ : f 0 = g 0 := by simp [f, g, hT, z.start]
  have hf (s : ℝ) : HasDerivAt f (angular k (f s)) s := by
    simpa only [f, Function.comp_def, mul_one] using
      (z.turn (s + T)).comp s ((hasDerivAt_id' s).add_const T)
  have hg (s : ℝ) : HasDerivAt g (angular k (g s)) s := by
    have he : angular k (g s) = angular k (z.angle s) := by
      simp only [g, angular, radicand, Real.cos_add_two_pi]
    rw [he]
    exact (z.turn s).add_const _
  exact unique_on_window (angular_smooth k) (T := |t| + 1) (by positivity)
    h₀ (fun s _ => hf s) (fun s _ => hg s)
    (abs_le.mp (by linarith : |t| ≤ |t| + 1))

/-- The nonzero period has explicit bounds. The two endpoints of the
positive range [1/2,1] are attained within the first cycle. -/
theorem Orbit.cycle (hk : 0 < k) :
    ∃ T, 0 < T ∧ 3 * k * T ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ 6 * k * T ∧
      (∀ t, z.radius (t + T) = z.radius t ∧ z.velocity (t + T) = z.velocity t) ∧
      ∃ s, 0 < s ∧ s < T ∧ z.radius s = 1 / 2 ∧ z.velocity s = 0 := by
  obtain ⟨T,ht,hT⟩ := z.reach hk (show 0 < 2 * Real.pi by positivity)
  obtain ⟨s,hs,hS⟩ := z.reach hk Real.pi_pos
  have hb := z.travel hk ht
  rw [hT] at hb
  refine ⟨T, ht, hb.1, hb.2, ?_, s, hs, ?_, ?_⟩
  · intro t
    constructor
    · simp only [Orbit.radius, z.shift hT, value, Real.cos_add_two_pi]
    · simp only [Orbit.velocity, z.shift hT, tangentValue, angular, radicand,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
  · apply (z.increasing hk).lt_iff_lt.mp
    rw [hS, hT]
    linarith [Real.pi_pos]
  · norm_num [Orbit.radius, Orbit.velocity, hS, value, tangentValue]

end Quartic

end SeedCore.V5.RadialU

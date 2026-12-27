import SeedCore.V5.Green.B8GreenTorus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # B8.1. Średnia na mierze Lebesgue'a komórki okresowej -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L0_Seed
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add rot_zero)
open SeedCore.L4_DiracWilsonConservation (hasDerivAt_rot)
open MeasureTheory
open scoped ContDiff

def mean (f : Coord → ℝ) : ℝ := ∫ y in Set.Icc (0 : Coord) 1, f y

theorem phase_analytic (k : Wave) : ContDiff ℝ ω (phase k) := by
  have hf : ContDiff ℝ ω (fun y : Coord => ∑ a, momentum k a * y a) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hf.cos).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf.sin))

theorem tone_analytic (k : Wave) (c : ℂ) : ContDiff ℝ ω (tone k c) :=
  Complex.reCLM.contDiff.comp (contDiff_const.mul (phase_analytic k))

theorem phase_axis_integral (k : Wave) (a : Fin 3) (ha : k a ≠ 0) :
    (∫ t in Set.Icc (0 : ℝ) 1, rot (momentum k a * t)) = 0 := by
  have hp : momentum k a ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr ha)
  have hc : Continuous rot :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rot t).continuousAt
  have h (s : ℝ) : HasDerivAt (fun t => rot (momentum k a * t))
      (Complex.I * (momentum k a : ℂ) * rot (momentum k a * s)) s := by
    refine ((hasDerivAt_rot _).scomp s ((hasDerivAt_id' s).const_mul (momentum k a))).congr_deriv ?_
    simp only [Complex.real_smul, mul_one]
    ring
  have hi : Continuous (fun t => Complex.I * (momentum k a : ℂ) * rot (momentum k a * t)) :=
    continuous_const.mul (hc.comp (continuous_const.mul continuous_id))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (hi.intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul, mul_one, mul_zero,
    momentum_period, rot_zero, sub_self] at he
  rw [integral_Icc_eq_integral_Ioc]
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp))

theorem phase_integral (k : Wave) (hk : k ≠ 0) :
    (∫ y in Set.Icc (0 : Coord) 1, phase k y) = 0 := by
  have hf : phase k = fun y => ∏ a, rot (momentum k a * y a) := by
    funext y
    simp only [phase, Fin.sum_univ_three, Fin.prod_univ_three, rot_add]
  rw [hf, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun a t => rot (momentum k a * t))]
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
  exact Finset.prod_eq_zero (Finset.mem_univ a) (phase_axis_integral k a ha)

theorem tone_mean (k : Wave) (c : ℂ) :
    mean (tone k c) = if k = 0 then c.re else 0 := by
  by_cases hk : k = 0
  · rw [hk, ite_eq_left rfl, mean]
    simp only [tone_const]
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc_pi]
  · have hi : IntegrableOn (fun y => c * phase k y) (Set.Icc (0 : Coord) 1) :=
      (continuous_const.mul (phase_analytic k).continuous).integrableOn_Icc
    rw [ite_eq_right hk, mean]
    change (∫ y in Set.Icc (0 : Coord) 1, RCLike.re (c * phase k y)) = 0
    rw [integral_re hi, integral_const_mul, phase_integral k hk, mul_zero, map_zero]

variable {ι : Type} [Fintype ι]

theorem packet_analytic (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) :
    ContDiff ℝ ω (packet k c w) :=
  ContDiff.sum fun i _ => contDiff_const.mul (tone_analytic (k i) (c i))

theorem packet_mean (k : ι → Wave) (c : ι → ℂ) (w : Wave → ℝ) :
    mean (packet k c w) = w 0 * zeroPart k c := by
  unfold mean packet zeroPart
  have hi (i : ι) : IntegrableOn (fun y => w (k i) * tone (k i) (c i) y)
      (Set.Icc (0 : Coord) 1) :=
    (continuous_const.mul (tone_analytic (k i) (c i)).continuous).integrableOn_Icc
  rw [integral_finsetSum (f := fun i y => w (k i) * tone (k i) (c i) y)
    Finset.univ (fun i _ => hi i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, ← mean, tone_mean]
  by_cases hi : k i = 0 <;> simp [hi]

theorem source_mean (k : ι → Wave) (c : ι → ℂ) : mean (source k c) = zeroPart k c := by
  rw [source, packet_mean, one_mul]

theorem inverse_mean (k : ι → Wave) (c : ι → ℂ) : mean (inverse k c) = 0 := by
  rw [inverse, packet_mean, eigen_zero, inv_zero, zero_mul]

/-- Pełne równanie na torusie jednostkowym z kontrolą rzeczywistej średniej. -/
theorem inverse_poisson (k : ι → Wave) (c : ι → ℂ) (hf : mean (source k c) = 0) :
    ContDiff ℝ ω (inverse k c) ∧
    (∀ y a, inverse k c (Function.update y a (y a + 1)) = inverse k c y) ∧
    mean (inverse k c) = 0 ∧ minusDelta (inverse k c) = source k c := by
  refine ⟨packet_analytic _ _ _, packet_period _ _ _, inverse_mean _ _, ?_⟩
  funext y
  rw [inverse_pde, ← source_mean, hf, sub_zero]

end SeedCore.V5.B8Green

end

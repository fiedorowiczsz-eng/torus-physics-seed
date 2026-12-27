import SeedCore.V5.EYMH.B4EYBPS
import SeedCore.V5.EYMH.B4EYMain
import SeedCore.V5.EYMH.B4EYCounter
import SeedCore.V5.EYMH.B4EYOrigin
import SeedCore.V5.EYMH.B4EYRN
import SeedCore.V5.EYMH.B4EYReduction

/-! # Niezależne kontrole współczynników i wariacji funkcjonału -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY
namespace Tests

open Set Coord MeasureTheory

/-- N = 3/4, energia kinetyczna = 17, potencjał = 49/8. -/
def sample : Jet :=
  ⟨fun i => match i with
    | mass => 1 / 4
    | logA => 0
    | yangMills => 2
    | higgs => 0,
   fun i => match i with
    | mass => 453 / 8
    | logA => 51
    | yangMills => 3
    | higgs => 2⟩

theorem coefficients :
    dValue 3 5 2 sample mass = 51 ∧ dValue 3 5 2 sample logA = 0 ∧
    dValue 3 5 2 sample yangMills = -9 ∧ dSlope 3 5 2 sample logA = 0 ∧
    dSlope 3 5 2 sample yangMills = -27 / 2 ∧ dSlope 3 5 2 sample higgs = -18 := by
  simp only [dValue_eq 3 5 two_ne_zero, dSlope_eq 3 5 two_ne_zero]
  norm_num [sample, force, momentum, lagrangian, energy, kinetic, potential, metricN, sourceW]

def bow (r : ℝ) : ℝ := (r - 1) * (2 - r)

theorem bow_integral : (∫ r in (1 : ℝ)..2, (-1 / 2 : ℝ) * bow r) = -1 / 12 := by
  let p := fun r : ℝ => r ^ 3 / 6 - 3 * r ^ 2 / 4 + r
  have hd : ∀ r, HasDerivAt p ((-1 / 2 : ℝ) * bow r) r := by
    intro r
    have hr := hasDerivAt_id' r
    have h₁ := (hr.fun_pow 3).div_const 6
    have h₂ := ((hr.fun_pow 2).const_mul 3).div_const 4
    refine ((h₁.sub h₂).add hr).congr_deriv ?_
    unfold bow
    ring
  have hc : Continuous (fun r => (-1 / 2 : ℝ) * bow r) := by unfold bow; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable 1 2)]
  norm_num [p]

/-- Wariacja W o zerowych końcach daje liczbę niezerową mimo zerowej
wartości działania i spełnienia obu równań metryki. -/
theorem nonzero_direction (lam : ℝ) :
    action (1 / 4) lam 1 2 (linearMass (1 / 4)) = 0 ∧
    FixedEnds 1 2 (single yangMills bow) ∧
    HasDerivAt (fun t => action (1 / 4) lam 1 2
      (vary (linearMass (1 / 4)) (single yangMills bow) t)) (-1 / 12) 0 := by
  have hv : C1 1 2 bow :=
    ((C1.id 1 2).sub (C1.const 1 2 1)).mul ((C1.const 1 2 2).sub (C1.id 1 2))
  refine ⟨?_, fixed_single (by norm_num [bow]) (by norm_num [bow]) _, ?_⟩
  · simp [action, lagrangian, jet, energy, kinetic, potential, linearMass, profiles]
  · have hf := (linearMass_classical (1 / 4) 1 2).reg
    refine (first_variation_single (1 / 4) lam zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
      hf yangMills hv).congr_deriv ?_
    refine Eq.trans ?_ bow_integral
    apply intervalIntegral.integral_congr
    intro r _
    simp only [radialForce, radialMomentum, force, momentum, sourceW, jet, linearMass, profiles,
      deriv_const, Real.exp_zero, one_pow, sub_self, zero_div]
    ring

/-- Na wybranym przedziale czynnik metryczny znika we wnętrzu. -/
theorem extremal_stationary :
    radialN (abelian 1 1) 1 = 0 ∧ Stationary 1 7 (1 / 2) 2 (abelian 1 1) := by
  constructor
  · rw [abelian_metric 1 1 one_ne_zero]
    norm_num
  · exact abelian_stationary one_ne_zero 7 1 (by norm_num) (by norm_num)

/-- Sprawdzenie znaku i orientacji wyrazu brzegowego na profilu stacjonarnym. -/
theorem nonzero_boundary :
    HasDerivAt (fun t => action 1 7 (1 / 2) 2
      (vary (abelian 1 1) (single mass (fun r => r)) t)) (3 / 2) 0 := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) < 2 := by norm_num
  refine (extremal_stationary.2.boundary_derivative ha hab (abelian_classical 1 1 ha).reg
    (regular_single (C1.id _ _) mass)).congr_deriv ?_
  rw [boundary_explicit, boundary_explicit]
  norm_num [abelian, profiles, single]

theorem decoupled_bps :
    ProbeStationary 0 1 3 flatBPS ∧ ¬ ProbeStationary 0 1 2 (linearMass 0) :=
  ⟨(flatBPS_stationary zero_lt_one (by norm_num)).2, (zero_coupling_counterexample 0).2.2⟩

end Tests
end SeedCore.V5.B4EY

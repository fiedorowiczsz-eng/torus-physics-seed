import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace SeedCore.V5.Transport

open MeasureTheory Set
open scoped Interval
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {A : ℝ → X →L[ℝ] X} {a : ℝ} {v : X}

/-- Chronologically ordered Volterra series. Operators at different
times need not commute. The time parameter ranges over the whole line. -/
def term (A : ℝ → X →L[ℝ] X) (a : ℝ) (v : X) : ℕ → ℝ → X
  | 0 => fun _ => v
  | n+1 => fun t => ∫ s in a..t, A s (term A a v n s)

theorem term_cont (hA : Continuous A) (a : ℝ) (v : X) (n : ℕ) :
    Continuous (term A a v n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (intervalIntegral.differentiable_integral_of_continuous
      (hA.clm_apply ih)).continuous

theorem term_rate (hA : Continuous A) (a : ℝ) (v : X) (n : ℕ) (t : ℝ) :
    HasDerivAt (term A a v (n+1)) (A t (term A a v n t)) t := by
  have hc := hA.clm_apply (term_cont hA a v n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem term_bound (hA : Continuous A) (v : X) {R M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s, |s-a| ≤ R → ‖A s‖ ≤ M) (n : ℕ) (t : ℝ) (ht : |t-a| ≤ R) :
    ‖term A a v n t‖ ≤ ‖v‖ * ((M * |t-a|)^n / n.factorial) := by
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    have hc := hA.clm_apply (term_cont hA a v n)
    let L : ℝ := ‖v‖ * M^(n+1) / n.factorial
    have hg : Continuous (fun s : ℝ => L * |s-a| ^ n) := by fun_prop
    rw [term]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    calc
      _ ≤ ∫ s in Ι a t, L * |s-a|^n := by
        have hf : IntegrableOn (fun s => ‖A s (term A a v n s)‖) (Ι a t) volume :=
          intervalIntegrable_iff.mp (hc.norm.intervalIntegrable a t)
        have hk : IntegrableOn (fun s => L * |s-a|^n) (Ι a t) volume :=
          intervalIntegrable_iff.mp (hg.intervalIntegrable a t)
        refine setIntegral_mono_on hf hk measurableSet_uIoc ?_
        intro s hs
        have h := (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)).trans ht
        refine ((A s).le_opNorm (term A a v n s)).trans ?_
        refine (mul_le_mul (hb s h) (ih s h) (norm_nonneg _) hM).trans_eq ?_
        dsimp [L]
        rw [mul_pow,pow_succ M]
        ring
      _ = _ := by
        rw [integral_const_mul,integral_pow_abs_sub_uIoc,Nat.factorial_succ,
          Nat.cast_mul,Nat.cast_succ,mul_pow]
        unfold L
        field_simp

omit [CompleteSpace X] in
theorem compact_bound (hA : Continuous A) (a R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |s-a| ≤ R → ‖A s‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a-R) (b := a+R)).bddAbove_image hA.norm.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro s hs
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  exact (hM (mem_image_of_mem _ (show s ∈ Icc (a-R) (a+R) from ⟨by linarith,by linarith⟩))).trans
    (le_max_left _ _)

end SeedCore.V5.Transport

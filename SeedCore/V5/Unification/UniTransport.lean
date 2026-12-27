import SeedCore.V5.Unification.UniDyson

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace SeedCore.V5.Transport

open MeasureTheory Set
open scoped Interval
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {A : ℝ → X →L[ℝ] X} {a : ℝ} {v : X}

theorem converges (hA : Continuous A) (a : ℝ) (v : X) (t : ℝ) :
    Summable fun n => term A a v n t := by
  obtain ⟨M,hm,hb⟩ := compact_bound hA a |t-a|
  exact Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (M*|t-a|)).mul_left ‖v‖)
    (fun n => term_bound hA v hm hb n t le_rfl)

def transport (A : ℝ → X →L[ℝ] X) (a : ℝ) (v : X) (t : ℝ) := ∑' n, term A a v n t

theorem transport_eq (hA : Continuous A) (a : ℝ) (v : X) :
    transport A a v = fun t => v + ∑' n : ℕ, term A a v (n+1) t := by
  funext t
  exact (converges hA a v t).tsum_eq_zero_add

theorem transport_start (hA : Continuous A) (a : ℝ) (v : X) :
    transport A a v a = v := by
  simp [transport_eq hA,term]

/-- Jointly noncommuting, time-dependent continuous coefficients.
No growth bound as |t| tends to infinity is used. -/
theorem transport_rate (hA : Continuous A) (a : ℝ) (v : X) (t : ℝ) :
    HasDerivAt (transport A a v) (A t (transport A a v t)) t := by
  let R := |t-a| + 1
  have ht : |t-a| < R := lt_add_one _
  obtain ⟨M,hm,hb⟩ := compact_bound hA a R
  let u := fun n : ℕ => M * (‖v‖ * ((M * R)^n / n.factorial))
  have hu : Summable u := ((Real.summable_pow_div_factorial (M*R)).mul_left ‖v‖).mul_left M
  have hd : HasDerivAt (fun y => ∑' n : ℕ, term A a v (n+1) y)
      (∑' n : ℕ, A t (term A a v n t)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n => term A a v (n+1)) (g' := fun n y => A y (term A a v n y))
      hu (isOpen_Ioo (a := a-R) (b := a+R)) isPreconnected_Ioo
      (fun n s _ => term_rate hA a v n s) ?_ ?_ ((summable_nat_add_iff 1).mpr
        (converges hA a v t)) ?_
    · intro n s hs
      have hh : |s-a| ≤ R := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
      refine ((A s).le_opNorm _).trans ?_
      apply mul_le_mul (hb s hh) _ (norm_nonneg _) hm
      refine (term_bound hA v hm hb n s hh).trans ?_
      gcongr
    all_goals exact ⟨by linarith [(abs_lt.mp ht).1],by linarith [(abs_lt.mp ht).2]⟩
  have he : A t (transport A a v t) = ∑' n, A t (term A a v n t) :=
    (A t).map_tsum (converges hA a v t)
  rw [he,transport_eq hA a v]
  exact hd.const_add v

end SeedCore.V5.Transport

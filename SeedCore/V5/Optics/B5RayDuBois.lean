import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
The vector-valued du Bois-Reymond lemma. The test is built from the continuous
momentum itself by subtracting an antiderivative and its mean. Thus the
momentum is proved to be differentiable, with no second derivative postulated.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : ℝ} {F P : ℝ → E}

/-- Endpoint-preserving infinitesimal displacements. -/
def IsTest (a b : ℝ) (η : ℝ → E) : Prop :=
  ContDiff ℝ 1 η ∧ η a = 0 ∧ η b = 0

/-- The weak equation pairs the force with the displacement and the momentum
with the time derivative of the displacement. -/
def WeakEquation (a b : ℝ) (F P : ℝ → E) : Prop :=
  ∀ η, IsTest a b η → (∫ t in a..b, ⟪F t, η t⟫ + ⟪P t, deriv η t⟫) = 0

theorem pairing_continuous (hF : ContinuousOn F (Icc a b))
    (hP : ContinuousOn P (Icc a b)) {η : ℝ → E} (hη : ContDiff ℝ 1 η) :
    ContinuousOn (fun t => ⟪F t, η t⟫ + ⟪P t, deriv η t⟫) (Icc a b) :=
  (hF.inner hη.continuous.continuousOn).add
    (hP.inner (contDiff_one_iff_deriv.mp hη).2.continuousOn)

/-- Integration by parts with both endpoint terms displayed. -/
theorem integrate_pairing (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hP : ContinuousOn P (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt P (F t) t)
    {η : ℝ → E} (hη : ContDiff ℝ 1 η) :
    (∫ t in a..b, ⟪F t, η t⟫ + ⟪P t, deriv η t⟫) = ⟪P b, η b⟫ - ⟪P a, η a⟫ := by
  refine integral_eq_sub_of_hasDerivAt_of_le (f := fun t => ⟪P t, η t⟫)
    (f' := fun t => ⟪F t, η t⟫ + ⟪P t, deriv η t⟫) hab
    (hP.inner hη.continuous.continuousOn) ?_
    ((pairing_continuous hF hP hη).intervalIntegrable_of_Icc hab)
  intro t ht
  exact ((hd t ht).inner ℝ ((contDiff_one_iff_deriv.mp hη).1 t).hasDerivAt
    ).congr_deriv (add_comm _ _)

theorem weak_of_deriv (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hP : ContinuousOn P (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt P (F t) t) :
    WeakEquation a b F P := by
  rintro η ⟨hη, ha, hb⟩
  rw [integrate_pairing hab hF hP hd hη, ha, hb, inner_zero_right, inner_zero_right, sub_zero]

variable [CompleteSpace E]

/-- Clamping at the endpoints gives a continuous global extension and hence a
global C¹ primitive with the desired derivative on the closed interval. -/
theorem primitive_on_interval (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) :
    ∃ Q : ℝ → E, ContDiff ℝ 1 Q ∧ Q a = 0 ∧ Q b = (∫ t in a..b, F t) ∧
      ∀ t ∈ Icc a b, HasDerivAt Q (F t) t := by
  let G := IccExtend hab (fun t : Icc a b => F t)
  have hc : Continuous G := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hF)
  have he : EqOn G F (Icc a b) := fun _ ht => IccExtend_of_mem hab _ ht
  let Q : ℝ → E := fun u => ∫ t in a..u, G t
  have hd (t : ℝ) : HasDerivAt Q (G t) t := (hc.integral_hasStrictDerivAt a t).hasDerivAt
  refine ⟨Q, contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,
    integral_same, ?_, fun t ht => (hd t).congr_deriv (he ht)⟩
  · rw [show deriv Q = G from funext fun t => (hd t).deriv]
    exact hc
  · exact integral_congr (by rwa [uIcc_of_le hab])

/-- The derivative of a zero-endpoint test can realize any continuous
zero-mean vector field on the segment. -/
theorem test_from_zero_mean (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hz : (∫ t in a..b, F t) = 0) :
    ∃ η, IsTest a b η ∧ EqOn (deriv η) F (Icc a b) := by
  obtain ⟨η, hc, ha, hb, hd⟩ := primitive_on_interval hab hF
  exact ⟨η, ⟨hc, ha, hb.trans hz⟩, fun t ht => (hd t ht).deriv⟩

/-- Two momenta with identical weak equation and the same mean coincide. -/
theorem weak_momentum_eq_of_mean (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hP : ContinuousOn P (Icc a b)) (hp : WeakEquation a b F P)
    {Q : ℝ → E} (hQ : ContinuousOn Q (Icc a b)) (hq : WeakEquation a b F Q)
    (hz : (∫ t in a..b, P t - Q t) = 0) :
    EqOn P Q (Icc a b) := by
  obtain ⟨η, hη, hd⟩ := test_from_zero_mean hab.le (hP.sub hQ) hz
  have hzero : (∫ t in a..b, ‖P t - Q t‖ ^ 2) = 0 := by
    have hsub := integral_sub ((pairing_continuous hF hP hη.1).intervalIntegrable_of_Icc
      (μ := volume) hab.le) ((pairing_continuous hF hQ hη.1).intervalIntegrable_of_Icc hab.le)
    rw [hp η hη, hq η hη, sub_zero] at hsub
    refine Eq.trans (integral_congr ?_) hsub
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have he : deriv η t = P t - Q t := hd ht
    dsimp only
    rw [he, add_sub_add_left_eq_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
  intro t ht
  by_contra hne
  have hpos := intervalIntegral.integral_pos hab ((hP.sub hQ).norm.pow 2)
    (fun s _ => sq_nonneg _) ⟨t, ht, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2⟩
  exact hpos.ne' hzero

/-- Du Bois-Reymond, including the converse, on an arbitrary nontrivial
compact segment. -/
theorem weak_iff_hasDerivAt (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hP : ContinuousOn P (Icc a b)) :
    WeakEquation a b F P ↔ ∀ t ∈ Ioo a b, HasDerivAt P (F t) t := by
  refine ⟨fun hp => ?_, weak_of_deriv hab.le hF hP⟩
  obtain ⟨G, hc, _, _, hd⟩ := primitive_on_interval hab.le hF
  let c : E := (b - a)⁻¹ • (∫ t in a..b, P t - G t)
  let Q : ℝ → E := fun t => G t + c
  have hQ : ContinuousOn Q (Icc a b) := hc.continuous.continuousOn.add continuousOn_const
  have hqd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt Q (F t) t :=
    (hd t (Ioo_subset_Icc_self ht)).add_const c
  have hz : (∫ t in a..b, P t - Q t) = 0 := by
    simp only [Q, ← sub_sub]
    have hi : IntervalIntegrable (fun t => P t - G t) volume a b :=
      (hP.sub hc.continuous.continuousOn).intervalIntegrable_of_Icc hab.le
    rw [integral_sub hi (intervalIntegrable_const (c := c)), intervalIntegral.integral_const]
    exact sub_eq_zero.mpr (smul_inv_smul₀ (sub_ne_zero.mpr hab.ne') _).symm
  have he := weak_momentum_eq_of_mean hab hF hP hp hQ (weak_of_deriv hab.le hF hQ hqd) hz
  intro t ht
  exact (hqd t ht).congr_of_eventuallyEq (he.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))

end SeedCore.V5.B5Ray

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B1YM

open scoped Topology NNReal
open Set Metric

/-! Lemat analityczny dla pola klasy C¹ w skończonym wymiarze.
Ograniczenie na ustalonym przedziale wystarczy wykazać dla równań z jednym
skalarnym mnożnikiem prędkości. Konstrukcja korzysta z twierdzenia Picarda
i gładkiego odcięcia, jak w L5_EmbeddedJRMaxwell. -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem fixed_on_interval {f : ℝ → X} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt f 0 t) {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    f u = f v := by
  have he := constant_of_has_deriv_right_zero
    (f := f) (a := a) (b := b)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  exact (he _ hu).trans (he _ hv).symm

theorem fixed_on_line {f : ℝ → X} (h : ∀ t, HasDerivAt f 0 t) (u v : ℝ) :
    f u = f v :=
  fixed_on_interval (a := min u v) (b := max u v) (fun t _ => h t)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

/-- Oszacowanie w obu kierunkach czasu, także dla pól o wzroście afinicznym. -/
theorem symmetric_growth {f d : ℝ → X} {T A B : ℝ}
    (hd : ∀ t ∈ Icc (-T) T, HasDerivAt f (d t) t)
    (hg : ∀ t ∈ Icc (-T) T, ‖d t‖ ≤ A * ‖f t‖ + B) :
    ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ gronwallBound ‖f 0‖ A B |t| := by
  have hf (ε : ℝ) (hε : |ε| = 1) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖f (ε * t)‖ ≤ gronwallBound ‖f 0‖ A B t := by
    have hm (r : ℝ) (hr : r ∈ Icc 0 T) : ε * r ∈ Icc (-T) T := by
      apply abs_le.mp
      rw [abs_mul, hε, one_mul, abs_of_nonneg hr.1]
      exact hr.2
    have hv (r : ℝ) (hr : r ∈ Icc 0 T) :
        HasDerivAt (fun s => f (ε * s)) (ε • d (ε * r)) r := by
      simpa only [mul_one, Function.comp_def] using
        (hd _ (hm r hr)).scomp r ((hasDerivAt_id' r).const_mul ε)
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun s => f (ε * s)) (f' := fun s => ε • d (ε * s))
      (a := 0) (b := T) (K := A) (ε := B) (δ := ‖f 0‖)
      (fun r hr => (hv r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hv r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
      (by simp) (fun r hr => by
        rw [norm_smul, Real.norm_eq_abs, hε, one_mul]
        exact hg _ (hm r (Ico_subset_Icc_self hr))) t ht
    simpa only [sub_zero] using h
  intro t ht
  have hp : |t| ∈ Icc (0 : ℝ) T := ⟨abs_nonneg _, abs_le.mpr ht⟩
  rcases le_total 0 t with hh | hh
  · simpa only [abs_of_nonneg hh, one_mul] using hf 1 abs_one _ hp
  · simpa only [abs_of_nonpos hh, neg_one_mul, neg_neg] using hf (-1) (by simp) _ hp

theorem gronwall_window (δ A B T : ℝ) :
    ∃ R : ℝ, ∀ t ∈ Icc (-T) T, gronwallBound δ A B |t| ≤ R := by
  have hc : Continuous (gronwallBound δ A B) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_gronwallBound δ A B t).continuousAt
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨R,fun t ht => (le_abs_self _).trans (hR _ ⟨abs_nonneg _, abs_le.mpr ht⟩)⟩

variable [FiniteDimensional ℝ X] {F : X → X}

theorem unique_on_window (hF : ContDiff ℝ 1 F) {T : ℝ} (hT : 0 < T)
    {s z : ℝ → X} (h₀ : s 0 = z 0)
    (hs : ∀ t ∈ Icc (-T) T, HasDerivAt s (F (s t)) t)
    (hz : ∀ t ∈ Icc (-T) T, HasDerivAt z (F (z t)) t) :
    EqOn s z (Icc (-T) T) := by
  have hcs : ContinuousOn s (Icc (-T) T) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have hcz : ContinuousOn z (Icc (-T) T) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hc := (isCompact_Icc.image_of_continuousOn hcs).union
    (isCompact_Icc.image_of_continuousOn hcz)
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : X)
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : X) R) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => F)
    (s := fun _ => closedBall (0 : X) R) (t₀ := 0)
    (fun _ _ => hK) ⟨neg_lt_zero.mpr hT,hT⟩ hcs
    (fun t ht => hs t (Ioo_subset_Icc_self ht))
    (fun t ht => hR (Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) hcz
    (fun t ht => hz t (Ioo_subset_Icc_self ht))
    (fun t ht => hR (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)) h₀

/-- Picard dla odciętego pola na kuli dostatecznie dużej na cały przedział. -/
theorem exists_on_window (hF : ContDiff ℝ 1 F) (x : X) {T : ℝ} (hT : 0 < T)
    (hb : ∃ R : ℝ, ∀ (s : ℝ → X) (η : ℝ → ℝ), s 0 = x → (∀ t, |η t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt s (η t • F (s t)) t) →
      ∀ t ∈ Icc (-T) T, ‖s t‖ ≤ R) :
    ∃ s : ℝ → X, s 0 = x ∧ ∀ t ∈ Icc (-T) T, HasDerivAt s (F (s t)) t := by
  obtain ⟨R,hR⟩ := hb
  let χ : ContDiffBump (0 : X) := ⟨max R 1,max R 1 + 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), lt_add_one _⟩
  let V := fun y => ContDiffBump.toFun χ y • F y
  have hc : ContDiff ℝ 1 V := (show ContDiff ℝ 1 (ContDiffBump.toFun χ) from χ.contDiff).smul hF
  have hs : HasCompactSupport V := χ.hasCompactSupport.smul_right (f' := F)
  obtain ⟨B,hB⟩ := hc.continuous.bounded_above_of_compact_support hs
  let M : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨T+1,by linarith⟩
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith
    (s := closedBall x ((M * L : ℝ≥0) : ℝ)) one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  have hPL : IsPicardLindelof (fun _ : ℝ => V) (tmin := -(T+1)) (tmax := T+1)
      ⟨0,⟨by linarith, by linarith⟩⟩ x (M * L) 0 M K :=
    IsPicardLindelof.of_time_independent (fun y _ => (hB y).trans (le_max_left _ _)) hK
      (by rw [NNReal.coe_mul, show (L : ℝ) = T + 1 from rfl]; simp)
  obtain ⟨s,h0,hd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hx : s 0 = x := h0
  let η := fun t => ContDiffBump.toFun χ (s t)
  have hη (t : ℝ) : |η t| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hv (t : ℝ) (ht : t ∈ Icc (-T) T) : HasDerivAt s (η t • F (s t)) t :=
    (hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  refine ⟨s,hx,fun t ht => ?_⟩
  have hr := hR s η hx hη hv t ht
  have he : η t = 1 := χ.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (hr.trans (le_max_left _ _)))
  simpa only [he, one_smul] using hv t ht

/-- Sklejenie na ℝ. Oszacowanie hb dotyczy dowolnego fragmentu rozwiązania,
nie zakłada istnienia żadnego z tych fragmentów. -/
theorem global_by_bound (hF : ContDiff ℝ 1 F) (x : X)
    (hb : ∀ T : ℝ, 0 < T → ∃ R : ℝ, ∀ (s : ℝ → X) (η : ℝ → ℝ),
      s 0 = x → (∀ t, |η t| ≤ 1) →
      (∀ t ∈ Icc (-T) T, HasDerivAt s (η t • F (s t)) t) →
      ∀ t ∈ Icc (-T) T, ‖s t‖ ≤ R) :
    ∃! s : ℝ → X, s 0 = x ∧ ∀ t, HasDerivAt s (F (s t)) t := by
  let R := fun t : ℝ => |t| + 1
  have hr (t : ℝ) : 0 < R t := by unfold R; positivity
  choose loc h0 hd using fun t => exists_on_window hF x (hr t) (hb _ (hr t))
  let s := fun t : ℝ => loc t t
  have hstart : s 0 = x := h0 0
  have he (v t : ℝ) (ht : t ∈ Icc (-(R v)) (R v)) : s t = loc v t := by
    have hsub {T W : ℝ} (h : T ≤ W) : Icc (-T) T ⊆ Icc (-W) W :=
      Icc_subset_Icc (neg_le_neg h) h
    exact unique_on_window hF (lt_min (hr t) (hr v)) ((h0 t).trans (h0 v).symm)
      (fun a ha => hd t a (hsub (min_le_left _ _) ha))
      (fun a ha => hd v a (hsub (min_le_right _ _) ha))
      (abs_le.mp (le_min (by unfold R; linarith) (abs_le.mpr ht)))
  have hs (t : ℝ) : HasDerivAt s (F (s t)) t := by
    have hlt : |t| < R t := by unfold R; linarith
    have hn : Icc (-(R t)) (R t) ∈ 𝓝 t :=
      Icc_mem_nhds (abs_lt.mp hlt).1 (abs_lt.mp hlt).2
    have hev : s =ᶠ[𝓝 t] loc t := Filter.eventually_of_mem hn fun v hv => he t v hv
    exact (hd t t (abs_le.mp hlt.le)).congr_of_eventuallyEq hev
  refine ⟨s,⟨hstart,hs⟩,?_⟩
  rintro z ⟨hz0,hz⟩
  funext t
  exact unique_on_window hF (hr t) (hz0.trans hstart.symm) (fun v _ => hz v)
    (fun v _ => hs v) (abs_le.mp (by unfold R; linarith))

end SeedCore.V5.B1YM

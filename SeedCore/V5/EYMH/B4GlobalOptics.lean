import SeedCore.V5.EYMH.B4GlobalRadius

/-!
One chart for the entire static interval, for the tensor equations
and the inverse construction from arbitrary flat electric and magnetic
fields. Polar coordinate singularities are left out explicitly.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

variable {I J : Set ℝ} {A B P R : ℝ → ℝ} {r₀ q₀ : ℝ}

/-- Both implications include the sources and derivatives. -/
def Transfer (J : Set ℝ) (A B P R : ℝ → ℝ) : Prop :=
  ∀ x : Point, x 1 ∈ J → 0 < sine x →
   (∀ F : Tensor, (∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) → ∀ S : Current,
    MaxwellAt (areal A B).metricField F S (radialMap R x) ↔
      PlebanskiAt A R (readE (pull R F)) (readB (pull R F)) (pullCurrent R S) x) ∧
   (∀ E M : B4Metric.Field, ∀ S : Current,
    MaxwellAt (areal A B).metricField (pull P (fieldTensor E M))
      (pullCurrent P (coordinateCurrent A R S)) (radialMap R x) ↔
      FlatAt E M (seedD A R E) (seedH A R M) (S x) x)

theorem Chart.transfer (h : Chart I J A B P R)
    (hd : ∀ r ∈ I, DifferentiableAt ℝ B r) : Transfer J A B P R := by
  intro x hx hs
  have hc := h.local_iso hx
  have hb := hd _ (h.returns hx)
  have he : ∀ᶠ q in 𝓝 (x 1), P (R q) = q := by
    filter_upwards [h.domain.mem_nhds hx] with q hq using h.right hq
  exact ⟨fun _ hf => areal_plebanski_iff hc hs hb hf,
    reconstruct_plebanski_iff hc hs hb he⟩

theorem global_plebanski (h : Static I A B) (hd : ∀ r ∈ I, DifferentiableAt ℝ B r)
    (h₀ : r₀ ∈ I) (hq : 0 < q₀) :
    ∃ (J : Set ℝ) (P R : ℝ → ℝ), P r₀ = q₀ ∧ R q₀ = r₀ ∧
      Chart I J A B P R ∧ Transfer J A B P R ∧
      (∀ r ∈ I, HasStrictDerivAt P (P r * Real.sqrt (B r) / r) r) ∧
      ∀ p : ℝ → ℝ, p r₀ = q₀ →
        (∀ r ∈ I, HasDerivAt p (p r * Real.sqrt (B r) / r) r) → EqOn p P I := by
  let Q := isoRadius B r₀ q₀
  let S := Function.invFunOn Q I
  have c : Chart I (Q '' I) A B Q S := h.chart h₀ hq
  have he : Q r₀ = q₀ := isoRadius_base _ _ _
  refine ⟨Q '' I,Q,S,he,he ▸ c.left h₀,c,c.transfer hd,h.forward h₀ q₀,?_⟩
  intro p hp hp' r hr
  simpa only [hp, div_self hq.ne', one_mul] using h.scale h₀ hq hp' r hr

/-- Smooth positive coefficients on the positive half-line need not
give the whole positive half-line as the range of the new radius. -/
theorem excluded_ball :
    let A : ℝ → ℝ := fun _ => 1
    let B : ℝ → ℝ := fun r => r ^ 2
    let Q := isoRadius B 1 1
    Static (Ioi 0) A B ∧ Q '' (Ioi 0) = Ioi (Real.exp (-1)) := by
  intro A B Q
  have h : Static (Ioi 0) A B := ⟨isOpen_Ioi,inferInstance,fun _ hr => hr,
    fun _ _ => zero_lt_one,fun _ hr => sq_pos_of_pos hr,
    (continuous_id.pow 2).continuousOn⟩
  let e (r : ℝ) := Real.exp (r-1)
  have hD (r) (hr : r ∈ Ioi (0 : ℝ)) : HasDerivAt e (e r * Real.sqrt (B r) / r) r := by
    have hp : 0 < r := hr
    refine (((hasDerivAt_id' r).sub_const 1).exp).congr_deriv ?_
    dsimp only [e,B]
    rw [Real.sqrt_sq hp.le,mul_one,mul_div_cancel_right₀ _ hp.ne']
  have he (r) (hr : 0 < r) : e r = Q r := by
    simpa only [e,sub_self,Real.exp_zero,div_one,one_mul] using
      h.scale (r₀ := 1) (q₀ := 1) (by simp) zero_lt_one hD r hr
  refine ⟨h,Set.ext fun q => ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,rfl⟩
    rw [← he r hr]
    exact Real.exp_lt_exp.mpr (by change 0 < r at hr; linarith)
  intro hq
  have hpos := (Real.exp_pos _).trans (show Real.exp (-1) < q from hq)
  have hl := (Real.exp_lt_exp.mp (show Real.exp (-1) < Real.exp (Real.log q) by
    rw [Real.exp_log hpos]; exact hq))
  have hr : 0 < Real.log q + 1 := by linarith
  refine ⟨Real.log q + 1,hr,?_⟩
  rw [← he _ hr]
  simp [e,Real.exp_log hpos]

end SeedCore.V5.B4Optics

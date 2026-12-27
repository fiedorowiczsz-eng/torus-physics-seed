import SeedCore.V5.Rellich.B7RelHF
import SeedCore.V5.Rellich.B7RelMatrixBase

/-!
# Derivatives along a fixed-overlap branch

The squared norm is stationary at the centre in this gauge. At other
parameters the expression for the slope uses the current squared norm.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
open Filter

namespace SeedCore.V5.B7Rel.IsBranch

variable {a e₀ : ℝ} {e : ℝ → ℝ} {n : ℕ∞ω}

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
variable {H : ℝ → E →ₗ[ℂ] E} {u r : E} {v : ℝ → E}

theorem of_le {m : ℕ∞ω} (h : IsBranch n H a e₀ u r e v) (hm : m ≤ n) :
    IsBranch m H a e₀ u r e v :=
  ⟨h.value, h.vector, h.value_reg.of_le hm, h.vector_reg.of_le hm, h.eigen, h.overlap, h.isolated⟩

/-- Re-centering keeps the reference fixed, even though the state has changed. -/
theorem recenter (h : IsBranch n H a e₀ u r e v) (hn : n ≠ ∞) :
    ∀ᶠ s in 𝓝 a, IsBranch n H s (e s) (v s) r e v := by
  have hc : Tendsto (fun s => (e s : ℂ)) (𝓝 a) (𝓝 (e₀ : ℂ)) := by
    rw [← h.value]
    exact (Complex.continuous_ofReal.continuousAt.comp h.value_reg.continuousAt).tendsto
  filter_upwards [h.regular_near hn, h.eigen.eventually_nhds, h.overlap.eventually_nhds,
    (tendsto_id.prodMk_nhds hc).eventually h.isolated.eventually_nhds] with s hreg he hv hi
  exact ⟨rfl, rfl, hreg.1, hreg.2, he, hv, hi⟩

theorem reference_tangent (h : IsBranch n H a e₀ u r e v) (hn : n ≠ 0) :
    ⟪r, deriv v a⟫_ℂ = 0 := by
  have hd := (hasDerivAt_const a r).inner ℂ (h.vector_reg.differentiableAt hn).hasDerivAt
  have hc : (fun _ : ℝ => (1 : ℂ)) =ᶠ[𝓝 a] (fun s => ⟪r, v s⟫_ℂ) :=
    h.overlap.mono fun _ hs => hs.symm
  have hz := (hd.congr_of_eventuallyEq hc).unique (hasDerivAt_const a (1 : ℂ))
  simpa only [inner_zero_left, add_zero] using hz

theorem norm_sq_stationary (h : IsBranch n H a e₀ u u e v) (hn : n ≠ 0) :
    HasDerivAt (fun s => ‖v s‖ ^ 2) 0 a := by
  have hv := (h.vector_reg.differentiableAt hn).hasDerivAt
  have ht := h.reference_tangent hn
  have hd : HasDerivAt (fun s => ⟪v s, v s⟫_ℂ) 0 a := by
    apply (hv.inner ℂ hv).congr_deriv
    rw [h.vector, ht, zero_add, ← inner_conj_symm, ht, map_zero]
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hd
  refine (hr.congr_deriv (map_zero _)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change ‖v s‖ ^ 2 = (⟪v s, v s⟫_ℂ).re
  have hi : ⟪v s, v s⟫_ℂ = (‖v s‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [hi, ← Complex.ofReal_pow, Complex.ofReal_re]

end General

/-- Hellmann–Feynman at every nearby parameter, with the current norm. -/
theorem matrix_hf_near {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ → Matrix ι ι ℂ} {u r : EuclideanSpace ℂ ι} {v : ℝ → EuclideanSpace ℂ ι}
    (h : IsBranch n (fun s => (H s).toEuclideanLin) a e₀ u r e v)
    (hn : n ≠ 0) (hH : ContDiffAt ℝ n H a) (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsHermitian) :
    ∀ᶠ s in 𝓝 a, HasDerivAt e
      ((⟪v s, (deriv H s).toEuclideanLin (v s)⟫_ℂ).re / ‖v s‖ ^ 2) s ∧
      ((deriv e s : ℝ) : ℂ) = ⟪v s, (deriv H s).toEuclideanLin (v s)⟫_ℂ / (‖v s‖ : ℂ) ^ 2 := by
  have h₁ := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have hc : (1 : ℕ∞ω) ≠ ∞ := by simp
  filter_upwards [(h.of_le h₁).recenter hc, (hH.of_le h₁).eventually hc,
    hHerm.eventually_nhds] with s hb hs hsym
  exact hb.hellmann_feynman_div one_ne_zero
    (hsym.mono fun _ hA => Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (hasDerivAt_matrix_action (hs.differentiableAt one_ne_zero).hasDerivAt _)

end SeedCore.V5.B7Rel.IsBranch

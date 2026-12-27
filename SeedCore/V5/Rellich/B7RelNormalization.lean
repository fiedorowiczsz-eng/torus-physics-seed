import SeedCore.V5.Rellich.B7RelMatrix

/-!
# Nonunit initial eigenvectors

Changing the reference to `u / ‖u‖²` keeps the vector itself fixed at the
base point. Equivalently, its overlap with `u` remains equal to `‖u‖²`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix.Norms.Elementwise
open Filter Module

namespace SeedCore.V5.B7Rel

section Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u v : E}

/-- Reference vector for a nonzero, possibly unnormalized state. -/
def reference (u : E) : E := ((‖u‖ : ℂ) ^ 2)⁻¹ • u

theorem overlap_reference_iff (hu : u ≠ 0) :
    ⟪reference u, v⟫_ℂ = 1 ↔ ⟪u, v⟫_ℂ = (‖u‖ : ℂ) ^ 2 := by
  have hn := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))
  rw [reference, inner_smul_left, map_inv₀, map_pow, Complex.conj_ofReal, inv_mul_eq_one₀ hn,
    eq_comm]

theorem overlap_reference (hu : u ≠ 0) : ⟪reference u, u⟫_ℂ = 1 :=
  (overlap_reference_iff hu).mpr (inner_self_eq_norm_sq_to_K u)

theorem reference_unit (hu : ‖u‖ = 1) : reference u = u := by
  simp [reference, hu]

/-- The specified unit-overlap equation through the given vector forces norm one. -/
theorem norm_eq_one_of_fixed_overlap {v : ℝ → E} {a : ℝ}
    (hv : v a = u) (h : ∀ᶠ s in 𝓝 a, ⟪u, v s⟫_ℂ = 1) : ‖u‖ = 1 := by
  have he := h.self_of_nhds
  rw [hv, inner_self_eq_norm_sq_to_K] at he
  change (‖u‖ : ℂ) ^ 2 = 1 at he
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one] at he
  apply (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp
  rw [one_pow]
  exact Complex.ofReal_injective he


/-- The factor is real, so moving it from the reference to the second vector
does not conjugate it into a different scalar. -/
theorem reference_inner (u w : E) :
    ⟪reference u, w⟫_ℂ = ((‖u‖ : ℂ) ^ 2)⁻¹ * ⟪u, w⟫_ℂ := by
  rw [reference, inner_smul_left, map_inv₀, map_pow, Complex.conj_ofReal]

end Reference

/-- Alternatively keep the original unit-overlap equation. Its initial vector
then has to be rescaled. The eigenvalue and its derivative stay unchanged. -/
theorem IsBranch.with_unit_overlap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {H : ℝ → E →ₗ[ℂ] E} {a e₀ : ℝ} {e : ℝ → ℝ} {v : ℝ → E} {u : E} {n : ℕ∞ω}
    (h : IsBranch n H a e₀ u (reference u) e v) :
    IsBranch n H a e₀ (reference u) u e (fun s => ((‖u‖ : ℂ) ^ 2)⁻¹ • v s) := by
  let c := ((‖u‖ : ℂ) ^ 2)⁻¹
  refine ⟨h.value, by rw [h.vector, reference], h.value_reg,
    (contDiffAt_const (c := c)).smul h.vector_reg, ?_, ?_, ?_⟩
  · filter_upwards [h.eigen] with s hs
    rw [map_smul, hs, smul_comm]
  · filter_upwards [h.overlap] with s hs
    rw [inner_smul_right, ← reference_inner, hs]
  · filter_upwards [h.isolated] with p hp
    intro w hw he
    obtain ⟨hz, hv⟩ := hp w hw he
    refine ⟨hz, hv.trans ?_⟩
    rw [reference_inner, smul_smul, mul_comm]


/-- Full corrected version for a nonzero initial vector, including a gauge
through the specified vector and the norm-squared denominator. -/
theorem rellich_matrix_nonunit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ℝ → Matrix ι ι ℂ} {a e₀ : ℝ} {u : EuclideanSpace ℂ ι} {n : ℕ∞ω}
    (hn : n ≠ 0) (hH : ContDiffAt ℝ n H a)
    (hHerm : ∀ᶠ s in 𝓝 a, (H s).IsHermitian)
    (hu : u ≠ 0) (he : (H a).toEuclideanLin u = (e₀ : ℂ) • u)
    (hs : finrank ℂ (End.eigenspace (H a).toEuclideanLin (e₀ : ℂ)) = 1) :
    ∃ e v, IsBranch n (fun s => (H s).toEuclideanLin) a e₀ u (reference u) e v ∧
      (∀ᶠ s in 𝓝 a, ⟪u, v s⟫_ℂ = (‖u‖ : ℂ) ^ 2) ∧
      HasDerivAt e ((⟪u, (deriv H a).toEuclideanLin u⟫_ℂ).re / ‖u‖ ^ 2) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, (deriv H a).toEuclideanLin u⟫_ℂ / (‖u‖ : ℂ) ^ 2 := by
  obtain ⟨e, v, hb⟩ := rellich_matrix_ref hH hHerm (overlap_reference hu) he hs
  exact ⟨e, v, hb, hb.overlap.mono fun _ h => (overlap_reference_iff hu).mp h,
    hb.hellmann_feynman_div hn
      (hHerm.mono fun _ h => Matrix.isSymmetric_toEuclideanLin_iff.mpr h)
      (hasDerivAt_matrix_action (hH.differentiableAt hn).hasDerivAt u)⟩

end SeedCore.V5.B7Rel

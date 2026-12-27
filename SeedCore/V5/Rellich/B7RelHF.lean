import SeedCore.V5.Rellich.B7RelBranch
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hellmann–Feynman from a local eigenbranch

For the lattice application it is often easier to differentiate the action on the
*fixed* initial state than to assemble an operator derivative. Pairing the local
eigenvalue equation with that state suffices.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ContDiff Topology
open Filter

namespace SeedCore.V5.B7Rel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
variable {H : ℝ → E →ₗ[ℂ] E} {a : ℝ} {e : ℝ → ℝ} {v : ℝ → E}

/-- Complex identity before normalization. The eigenpair equation need only hold locally. -/
theorem hellmann_feynman_local {de : ℝ} {dv y : E}
    (hH : ∀ᶠ s in 𝓝 a, (H s).IsSymmetric)
    (he : HasDerivAt e de a) (hv : HasDerivAt v dv a)
    (heig : ∀ᶠ s in 𝓝 a, H s (v s) = (e s : ℂ) • v s)
    (hy : HasDerivAt (fun s => H s (v a)) y a) :
    (de : ℂ) * ⟪v a, v a⟫_ℂ = ⟪v a, y⟫_ℂ := by
  have hec : HasDerivAt (fun s => (e s : ℂ)) (de : ℂ) a :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a he
  have hp : (fun s => ⟪v s, H s (v a)⟫_ℂ) =ᶠ[𝓝 a]
      (fun s => (e s : ℂ) * ⟪v s, v a⟫_ℂ) := by
    filter_upwards [hH, heig] with s hsym h₁
    exact inner_eigen_apply hsym h₁ (v a)
  have hl := hv.inner ℂ hy
  have hr := hec.mul (hv.inner ℂ (hasDerivAt_const a (v a)))
  have hd := (hr.congr_of_eventuallyEq hp).unique hl
  simp only [inner_zero_right, zero_add, heig.self_of_nhds, inner_smul_right] at hd
  exact add_right_cancel hd

namespace IsBranch

variable {n : ℕ∞ω} {e₀ : ℝ} {u r y : E} (h : IsBranch n H a e₀ u r e v)

include h

theorem hellmann_feynman_mul (hn : n ≠ 0) (hH : ∀ᶠ s in 𝓝 a, (H s).IsSymmetric)
    (hy : HasDerivAt (fun s => H s u) y a) :
    ((deriv e a : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 = ⟪u, y⟫_ℂ := by
  have hy' : HasDerivAt (fun s => H s (v a)) y a := by rw [h.vector]; exact hy
  have hx := hellmann_feynman_local hH (h.value_reg.differentiableAt hn).hasDerivAt
    (h.vector_reg.differentiableAt hn).hasDerivAt h.eigen hy'
  rwa [h.vector, inner_self_eq_norm_sq_to_K] at hx

/-- The norm factor is essential if the initial state is unnormalized. -/
theorem hellmann_feynman_div (hn : n ≠ 0) (hH : ∀ᶠ s in 𝓝 a, (H s).IsSymmetric)
    (hy : HasDerivAt (fun s => H s u) y a) :
    HasDerivAt e ((⟪u, y⟫_ℂ).re / ‖u‖ ^ 2) a ∧
      ((deriv e a : ℝ) : ℂ) = ⟪u, y⟫_ℂ / (‖u‖ : ℂ) ^ 2 := by
  have hu : u ≠ 0 := h.vector ▸ h.nonzero.self_of_nhds
  have hnorm := norm_ne_zero_iff.mpr hu
  have hx := h.hellmann_feynman_mul hn hH hy
  have hr : deriv e a * ‖u‖ ^ 2 = (⟪u, y⟫_ℂ).re := by
    rw [← hx, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨(h.value_reg.differentiableAt hn).hasDerivAt.congr_deriv
    ((eq_div_iff (pow_ne_zero 2 hnorm)).mpr hr),
    (eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnorm))).mpr hx⟩

/-- With a unit initial state, equality holds in ℂ, including vanishing imaginary part. -/
theorem hellmann_feynman (hn : n ≠ 0) (hH : ∀ᶠ s in 𝓝 a, (H s).IsSymmetric)
    (hu : ‖u‖ = 1) (hy : HasDerivAt (fun s => H s u) y a) :
    HasDerivAt e ((⟪u, y⟫_ℂ).re) a ∧ ((deriv e a : ℝ) : ℂ) = ⟪u, y⟫_ℂ := by
  simpa only [hu, Complex.ofReal_one, one_pow, div_one] using h.hellmann_feynman_div hn hH hy

end IsBranch
end SeedCore.V5.B7Rel

import SeedCore.V5.Rellich.B7RelNormalization
import SeedCore.V5.Zeeman.B7WilsonSimpleUnit
import SeedCore.V5.Zeeman.B7WilsonBounds

/-!
A single theorem from an isolated simple *level* of Dirac–Wilson to the
actual slope. The vector need not be normalized. Neither the perturbed
eigenvectors nor continuous eigenvalues are hypotheses. The Hilbert
norm in the denominator is the lattice sum v4, not the supremum norm.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open Filter Topology
open scoped InnerProductSpace ContDiff

namespace SeedCore.V5.B7Applied
open B7Rel B7Wilson
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]


def WilsonBranch (k : ℕ∞ω) (m r q : ℝ) (A : ℝ → LinkArray n) (t E : ℝ)
    (Ψ : DiracField n) (e : ℝ → ℝ) (v : ℝ → Hilbert n) :=
  IsBranch k (fun B => (ham m r q (A B)).toLinearMap) t E (toHilbert n Ψ)
    (reference (toHilbert n Ψ)) e v

variable {m r q E s t : ℝ} {Ψ : DiracField n} {A : ℝ → LinkArray n} {D : LinkArray n}

theorem branch {k : ℕ∞ω} (h : ContDiffAt ℝ k (fun B => ham m r q (A B)) t)
    (hn : Ψ ≠ 0) (he : Eigen m r q (A t) E Ψ)
    (hr : Module.finrank ℂ (Module.End.eigenspace (operator m r q (A t)).toLinearMap (E:ℂ)) = 1) :
    ∃ e v, WilsonBranch k m r q A t E Ψ e v := by
  have hn' : toHilbert n Ψ ≠ 0 := (map_ne_zero_iff (toHilbert n) (toHilbert n).injective).mpr hn
  exact rellich_operator h (.of_forall fun _ => ham_symmetric _ _ _ _)
    (overlap_reference hn') ((ham_eigen_iff _ _ _ _ _ _).mpr he)
    ((ham_finrank m r q (A t) E).trans hr)

theorem slope {k : ℕ∞ω} {e : ℝ → ℝ} {v : ℝ → Hilbert n}
    (h : WilsonBranch k m r q A t E Ψ e v) (hA : HasDerivAt A D t)
    (hs : s^2 = 1) (hc : Chiral s Ψ) :
    HasDerivAt e (shift s r q (A t) D Ψ / normD2 Ψ) t ∧
    (deriv e t = 0 ↔ r = 0 ∨ q = 0 ∨ linkSum D (orbital q (A t) Ψ) = 0) ∧
    |deriv e t| ≤ 3 * |q| * ‖D‖ * |r| := by
  unfold WilsonBranch at h
  have hn := ne_zero_of_overlap h.overlap.self_of_nhds
  obtain ⟨hv,hn',he⟩ := hilbert_to_field_branch (m := m) (r := r) (q := q)
    (A := A) (E := e) h.vector_reg.continuousAt hn h.eigen
  have hi : (toHilbert n).symm (v t) = Ψ := by rw [h.vector,ContinuousLinearEquiv.symm_apply_apply]
  have hc' : Chiral s ((toHilbert n).symm (v t)) := hi.symm ▸ hc
  have hd := hellmann_feynman_chiral hA hv hn' he hs hc'
  have hz := hf_chiral_zero_iff hA hv hn' he hs hc'
  rw [hi] at hd hz hn'
  refine ⟨hd,hz,?_⟩
  have hp := B7Wilson.normD2_pos hn'
  rw [hd.deriv,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact shift_bound r q _ D hc

theorem rellich_wilson (h : ContDiff ℝ 1 A) (hA : HasDerivAt A D t)
    (hn : Ψ ≠ 0) (he : Eigen m r q (A t) E Ψ)
    (hr : Module.finrank ℂ (Module.End.eigenspace (operator m r q (A t)).toLinearMap (E:ℂ)) = 1)
    (hs : s^2 = 1) (hc : Chiral s Ψ) :
    ∃ e v, WilsonBranch 1 m r q A t E Ψ e v ∧
      HasDerivAt e (shift s r q (A t) D Ψ / normD2 Ψ) t ∧
      (deriv e t = 0 ↔ r = 0 ∨ q = 0 ∨ linkSum D (orbital q (A t) Ψ) = 0) ∧
      |deriv e t| ≤ 3 * |q| * ‖D‖ * |r| := by
  obtain ⟨e,v,hb⟩ := branch (ham_contDiff m r q h).contDiffAt hn he hr
  exact ⟨e,v,hb,slope hb hA hs hc⟩

open B7Wilson.SimpleExample

/-- A slope at a simple eigenvalue. No branch is supplied by the caller. -/
theorem nonzero_at_four {k : ℕ∞ω} (hf : ContDiffAt ℝ k family 0) :
    ∃ e v, IsBranch k (fun B => (family B).toLinearMap) 0 4 initial initial e v ∧
      HasDerivAt e (-1/3) 0 ∧ deriv e 0 ≠ 0 := by
  have he : family 0 initial = ((4 : ℝ) : ℂ) • initial := by
    rw [Complex.ofReal_ofNat]; exact initial_eigen
  have hs : Module.finrank ℂ (Module.End.eigenspace (family 0).toLinearMap ((4 : ℝ):ℂ)) = 1 := by
    rw [Complex.ofReal_ofNat]; exact family_simple
  obtain ⟨e,v,hb⟩ := rellich_operator hf (.of_forall family_symmetric) (inner_unit initial_norm) he hs
  have hd := hilbert_branch_slope (v := v) (E := e) hb.vector_reg.continuousAt
    (ne_zero_of_overlap hb.overlap.self_of_nhds) hb.value hb.eigen
  exact ⟨e,v,hb,hd,by rw [hd.deriv]; norm_num⟩

theorem counterexample :
    ∃ e v, IsBranch 1 (fun B => (family B).toLinearMap) 0 4 initial initial e v ∧
      HasDerivAt e (-1/3) 0 ∧ deriv e 0 ≠ 0 :=
  nonzero_at_four family_C1.contDiffAt

end SeedCore.V5.B7Applied

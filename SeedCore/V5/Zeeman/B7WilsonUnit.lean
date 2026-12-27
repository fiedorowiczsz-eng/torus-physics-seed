import SeedCore.V5.Zeeman.B7WilsonHilbert

/-!
# B7.2. Normalizacja wejścia do twierdzenia o prostej wartości własnej

Przeskalowanie zachowuje równanie własne i zmienia element macierzowy
w iloraz przez normD2. Norma znana z typu funkcji v4 nie wchodzi do tego
ilorazu. Zawsze stosujemy normę z przestrzeni Hilberta.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

variable {n : Fin 3 → ℕ} {Ψ : DiracField n}

def unitVector (Ψ : DiracField n) : Hilbert n :=
  ((‖toHilbert n Ψ‖⁻¹ : ℝ) : ℂ) • toHilbert n Ψ

theorem unitVector_norm (hn : Ψ ≠ 0) : ‖unitVector Ψ‖ = 1 := by
  have hp : ‖toHilbert n Ψ‖ ≠ 0 := norm_ne_zero_iff.mpr fun h =>
    hn ((toHilbert n).injective (h.trans (map_zero (toHilbert n)).symm))
  rw [unitVector, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hp]

theorem unitVector_chiral {s : ℝ} (hc : Chiral s Ψ) :
    Chiral s ((toHilbert n).symm (unitVector Ψ)) := by
  rw [unitVector, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  change ((‖toHilbert n Ψ‖⁻¹ : ℝ) : ℂ) • betaD Ψ =
    (s : ℂ) • ((‖toHilbert n Ψ‖⁻¹ : ℝ) : ℂ) • Ψ
  unfold Chiral at hc
  rw [hc, smul_comm]

variable [∀ a, NeZero (n a)]

theorem unitVector_eigen {m r q E : ℝ} {A : LinkArray n} (he : Eigen m r q A E Ψ) :
    ham m r q A (unitVector Ψ) = (E : ℂ) • unitVector Ψ := by
  rw [unitVector, map_smul, (ham_eigen_iff m r q A E Ψ).mpr he, smul_comm]

theorem unitVector_dHam (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    inner ℂ (unitVector Ψ) (dHam r q A D (unitVector Ψ)) =
      innerD Ψ (dH r q A D Ψ) / (normD2 Ψ : ℂ) := by
  rw [unitVector, map_smul, inner_smul_left, inner_smul_right, dHam_apply, toHilbert_inner,
    Complex.conj_ofReal, ← toHilbert_norm_sq, Complex.ofReal_pow, Complex.ofReal_inv]
  ring

theorem unitVector_dHam_chiral (r q : ℝ) (A D : LinkArray n) {s : ℝ} (hs : s ^ 2 = 1)
    (hc : Chiral s Ψ) :
    inner ℂ (unitVector Ψ) (dHam r q A D (unitVector Ψ)) =
      ((shift s r q A D Ψ / normD2 Ψ : ℝ) : ℂ) := by
  rw [unitVector_dHam, chiral_dH r q A D hs hc, Complex.ofReal_div]

theorem hilbert_to_field_branch {m r q t : ℝ} {A : ℝ → LinkArray n}
    {v : ℝ → Hilbert n} {E : ℝ → ℝ} (hv : ContinuousAt v t)
    (hn : v t ≠ 0) (he : ∀ᶠ B in 𝓝 t, ham m r q (A B) (v B) = (E B : ℂ) • v B) :
    ContinuousAt (fun B => (toHilbert n).symm (v B)) t ∧ (toHilbert n).symm (v t) ≠ 0 ∧
      (∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) ((toHilbert n).symm (v B))) := by
  refine ⟨(toHilbert n).symm.continuous.continuousAt.comp hv,?_,?_⟩
  · exact fun h => hn ((toHilbert n).symm.injective
      (h.trans (map_zero (toHilbert n).symm).symm))
  · filter_upwards [he] with B hb
    rwa [← ham_eigen_iff, ContinuousLinearEquiv.apply_symm_apply]

end SeedCore.V5.B7Wilson

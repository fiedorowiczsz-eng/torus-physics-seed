import SeedCore.V5.Zeeman.B7WilsonBounds
import SeedCore.V5.Zeeman.B7WilsonHilbert
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# B7.2. Poprawka w normie operatorowej ℓ²

Oszacowanie formy przenosimy na normę przez iloraz Rayleigha.
Stała jest niezależna od potencjału, masy, rozmiaru kraty i gałęzi.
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

open Asymptotics Filter

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def wHam (r q : ℝ) (A : LinkArray n) : Hilbert n →L[ℂ] Hilbert n :=
  ham 0 r q A - ham 0 0 q A

def dWHam (r q : ℝ) (A D : LinkArray n) : Hilbert n →L[ℂ] Hilbert n :=
  dHam r q A D - dHam 0 q A D

theorem wHam_apply (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    wHam r q A (toHilbert n Ψ) = toHilbert n (wilsonPart r q A Ψ) := by
  have hz : wilsonPart 0 q A Ψ = 0 := by
    funext x
    simp [wilsonPart]
  rw [wHam, sub_apply, ham_apply, ham_apply, ← map_sub,
    diracWilsonH_split, diracWilsonH_split, hz, add_zero, add_sub_cancel_left]

theorem dWHam_apply (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    dWHam r q A D (toHilbert n Ψ) = toHilbert n (dWilson r q A D Ψ) := by
  have hz : dWilson 0 q A D Ψ = 0 := by
    funext x
    simp [dWilson]
  rw [dWHam, sub_apply, dHam_apply, dHam_apply, ← map_sub,
    dH, dH, hz, add_zero, add_sub_cancel_left]

theorem wHam_hasDerivAt (r q : ℝ) {A : ℝ → LinkArray n} {D : LinkArray n}
    {t : ℝ} (hA : HasDerivAt A D t) :
    HasDerivAt (fun B => wHam r q (A B)) (dWHam r q (A t) D) t :=
  (ham_hasDerivAt 0 r q hA).sub (ham_hasDerivAt 0 0 q hA)

theorem dHam_symmetric (r q : ℝ) (A D : LinkArray n) :
    (dHam r q A D).toLinearMap.IsSymmetric := by
  intro u v
  obtain ⟨Φ,rfl⟩ := (toHilbert n).surjective u
  obtain ⟨Ψ,rfl⟩ := (toHilbert n).surjective v
  change inner ℂ (dHam r q A D (toHilbert n Φ)) (toHilbert n Ψ) =
    inner ℂ (toHilbert n Φ) (dHam r q A D (toHilbert n Ψ))
  rw [dHam_apply, dHam_apply, toHilbert_inner, toHilbert_inner, dH_hermitian]

theorem dWHam_symmetric (r q : ℝ) (A D : LinkArray n) :
    (dWHam r q A D).toLinearMap.IsSymmetric :=
  (dHam_symmetric r q A D).sub (dHam_symmetric 0 q A D)

theorem dWHam_rayleigh (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    (dWHam r q A D).rayleighQuotient (toHilbert n Ψ) =
      (innerD Ψ (dWilson r q A D Ψ)).re / normD2 Ψ := by
  change (inner ℂ (dWHam r q A D (toHilbert n Ψ)) (toHilbert n Ψ)).re /
    ‖toHilbert n Ψ‖ ^ 2 = _
  rw [dWHam_apply, toHilbert_inner, toHilbert_norm_sq, ← innerD_star Ψ, Complex.star_def,
    Complex.conj_re]

theorem dWHam_bound (r q : ℝ) (A D : LinkArray n) :
    ‖dWHam r q A D‖ ≤ 3 * |q| * ‖D‖ * |r| := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (dWHam_symmetric r q A D)]
  refine ciSup_le fun x => ?_
  obtain ⟨Ψ,rfl⟩ := (toHilbert n).surjective x
  by_cases hn : Ψ = 0
  · rw [hn, map_zero, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    positivity
  rw [dWHam_rayleigh, abs_div, abs_of_pos (normD2_pos hn), div_le_iff₀ (normD2_pos hn)]
  exact (Complex.abs_re_le_norm _).trans (dWilson_bound r q A D Ψ)

theorem dWHam_isBigO (q : ℝ) (A : ℝ → LinkArray n) (D : LinkArray n) :
    (fun r : ℝ => dWHam r q (A r) D) =O[𝓝 0] (fun r => r) := by
  refine IsBigO.of_bound (3 * |q| * ‖D‖) (Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs]
  exact dWHam_bound r q (A r) D

theorem dWilson_matrix_bound (r q : ℝ) (A D : LinkArray n) (Φ Ψ : DiracField n) :
    ‖innerD Φ (dWilson r q A D Ψ)‖ ≤
      ‖toHilbert n Φ‖ * (3 * |q| * ‖D‖ * |r| * ‖toHilbert n Ψ‖) := by
  rw [← toHilbert_inner, ← dWHam_apply]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((dWHam r q A D).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (dWHam_bound r q A D) (norm_nonneg _))

end SeedCore.V5.B7Wilson

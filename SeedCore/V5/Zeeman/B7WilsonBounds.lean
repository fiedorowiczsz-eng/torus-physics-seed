import SeedCore.V5.Zeeman.B7WilsonHF

/-!
# B7.2. Oszacowanie niezależne od tła i rozmiaru kraty

Norma D jest normą maksimum na łączach. Po podzieleniu przez normD2
stałą można wybrać jako 3 |q| ‖D‖, nawet dla stanów zależnych od r.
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

variable {n : Fin 3 → ℕ}

theorem pair_bound (u v : SeedPair) : ‖pairInner u v‖ ≤ (normSq u + normSq v) / 2 := by
  have hc (z w : ℂ) : ‖star z * w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  unfold pairInner normSq
  exact (norm_add_le _ _).trans ((add_le_add (hc u.1 v.1) (hc u.2 v.2)).trans_eq (by ring))

theorem pair_link_bound (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n) (u v : SeedPair) :
    |(pairInner u (star (gridLink q A a x) • v)).im| ≤ (normSq u + normSq v) / 2 := by
  have hnorm : normSq (star (gridLink q A a x) • v) = normSq v := by
    apply Complex.ofReal_injective
    rw [← pairInner_self, ← pairInner_self, pairInner_smul_left, pairInner_smul_right,
      star_star, ← mul_assoc, mul_comm (gridLink _ _ _ _), gridLink_unit, one_mul]
  exact (Complex.abs_im_le_norm _).trans ((pair_bound _ _).trans_eq (by rw [hnorm]))

variable [∀ a, NeZero (n a)]

theorem wilson_current_bound (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n)
    (a : Fin 3) (x : Sites n) :
    |wilsonLinkCurrent r q A Ψ a x| ≤
      |r| * ((diracDensity (Ψ x) + diracDensity (Ψ (after a x))) / 2) := by
  rw [wilsonLinkCurrent, abs_mul, Complex.add_im]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  refine (add_le_add (pair_link_bound q A a x _ _) (pair_link_bound q A a x _ _)).trans_eq ?_
  unfold diracDensity
  ring

theorem wilson_axis_bound (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n)
    (a : Fin 3) :
    |∑ x, D a x * wilsonLinkCurrent r q A Ψ a x| ≤ ‖D‖ * |r| * normD2 Ψ := by
  have hshift : (∑ x, diracDensity (Ψ (after a x))) = normD2 Ψ :=
    Equiv.sum_comp (translation (n := n) a) (fun x => diracDensity (Ψ x))
  calc
    _ ≤ ∑ x, |D a x * wilsonLinkCurrent r q A Ψ a x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ‖D‖ * (|r| * ((diracDensity (Ψ x) + diracDensity (Ψ (after a x))) / 2)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hd : |D a x| ≤ ‖D‖ := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (D a) x).trans (norm_le_pi_norm D a)
      rw [abs_mul]
      exact mul_le_mul hd (wilson_current_bound r q A Ψ a x) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hshift]
      unfold normD2
      ring

/-- Oszacowanie całej poprawki Wilsona również poza sektorem chiralnym. -/
theorem dWilson_bound (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) :
    ‖innerD Ψ (dWilson r q A D Ψ)‖ ≤ 3 * |q| * ‖D‖ * |r| * normD2 Ψ := by
  rw [dWilson_current, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, linkSum]
  calc
    _ ≤ |q| * ∑ a, |∑ x, D a x * wilsonLinkCurrent r q A Ψ a x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |q| * ∑ _a : Fin 3, ‖D‖ * |r| * normD2 Ψ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => wilson_axis_bound r q A D Ψ a)
        (abs_nonneg _)
    _ = _ := by rw [Fin.sum_univ_three]; ring

/-- Formalne O(r) dla dowolnych rodzin tła i stanów o wspólnym ograniczeniu normy. -/
theorem dWilson_isBigO (q : ℝ) (A : ℝ → LinkArray n) (D : LinkArray n)
    (Ψ : ℝ → DiracField n) {C : ℝ} (hC : ∀ᶠ r in 𝓝 (0 : ℝ), normD2 (Ψ r) ≤ C) :
    (fun r : ℝ => innerD (Ψ r) (dWilson r q (A r) D (Ψ r))) =O[𝓝 0] (fun r => r) := by
  refine IsBigO.of_bound (3 * |q| * ‖D‖ * C) ?_
  filter_upwards [hC] with r hr
  rw [Real.norm_eq_abs]
  exact (dWilson_bound r q (A r) D (Ψ r)).trans
    ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3 * |q| * ‖D‖ * |r|)).trans_eq
      (by ring))

theorem shift_bound (r q : ℝ) (A D : LinkArray n) {s : ℝ} {Ψ : DiracField n}
    (hc : Chiral s Ψ) :
    |shift s r q A D Ψ| ≤ 3 * |q| * ‖D‖ * |r| * normD2 Ψ := by
  have h := dWilson_bound r q A D Ψ
  rwa [chiral_dWilson r q A D hc, Complex.norm_real, Real.norm_eq_abs] at h

theorem chiral_slope_bound {m r q t : ℝ} {A : ℝ → LinkArray n} {D : LinkArray n}
    {Ψ : ℝ → DiracField n} {E : ℝ → ℝ}
    (hA : HasDerivAt A D t) (hΨ : ContinuousAt Ψ t)
    (hn : Ψ t ≠ 0) (he : ∀ᶠ B in 𝓝 t, Eigen m r q (A B) (E B) (Ψ B))
    {s : ℝ} (hs : s ^ 2 = 1) (hc : Chiral s (Ψ t)) :
    |deriv E t| ≤ 3 * |q| * ‖D‖ * |r| := by
  rw [(hellmann_feynman_chiral hA hΨ hn he hs hc).deriv, abs_div,
    abs_of_pos (normD2_pos hn), div_le_iff₀ (normD2_pos hn)]
  exact shift_bound r q (A t) D hc

theorem chiral_slope_isBigO {m q t s : ℝ} {A : ℝ → ℝ → LinkArray n} {D : LinkArray n}
    {Ψ : ℝ → ℝ → DiracField n} {E : ℝ → ℝ → ℝ}
    (hs : s ^ 2 = 1)
    (h : ∀ᶠ r in 𝓝[≠] (0 : ℝ), HasDerivAt (A r) D t ∧ ContinuousAt (Ψ r) t ∧
      Ψ r t ≠ 0 ∧ Chiral s (Ψ r t) ∧
      (∀ᶠ B in 𝓝 t, Eigen m r q (A r B) (E r B) (Ψ r B))) :
    (fun r => deriv (E r) t) =O[𝓝[≠] 0] (fun r => r) := by
  refine IsBigO.of_bound (3 * |q| * ‖D‖) ?_
  filter_upwards [h] with r hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact chiral_slope_bound hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2 hs hr.2.2.2.1

end SeedCore.V5.B7Wilson

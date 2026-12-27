import SeedCore.V5.Green.B8DeltaMidpoint
import SeedCore.V5.Green.B8DeltaGridLimit

/-!
Second-order quadrature for the continuous mean of a compact test inside
one period. The bound is uniform over all grid sizes and all mesh widths
for which the test and its reflected translate fit in the cube.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace SeedCore.V5.B8Delta

variable {φ : R3 → ℝ} {M R h : ℝ} {k : ℕ}

theorem taylor_one_formula {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {t : ℝ} (ht : t ≠ 0) :
    taylorWithinEval f 1 (uIcc 0 t) 0 t = f 0 + t * iteratedDeriv 1 f 0 := by
  have he : iteratedDerivWithin 1 f (uIcc 0 t) 0 = iteratedDeriv 1 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.symm)
      (hf.of_le (by norm_num)).contDiffAt left_mem_uIcc
  rw [taylorWithinEval_succ, taylor_within_zero_eval, he]
  norm_num [Nat.factorial, smul_eq_mul]

theorem symmetric_second_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hM : ∀ t, ‖iteratedDeriv 2 f t‖ ≤ M) :
    |f 1 + f (-1) - 2 * f 0| ≤ M := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  obtain ⟨s, _, h₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) (by norm_num : (0 : ℝ) ≠ 1) hf₂.contDiffOn
  obtain ⟨t, _, h₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) (by norm_num : (0 : ℝ) ≠ -1) hf₂.contDiffOn
  rw [taylor_one_formula hf one_ne_zero] at h₁
  rw [taylor_one_formula hf (by norm_num : (-1 : ℝ) ≠ 0)] at h₂
  norm_num [Nat.factorial] at h₁ h₂
  have hs := hM s
  have ht := hM t
  rw [Real.norm_eq_abs, abs_le] at hs ht
  rw [abs_le]
  constructor <;> linarith

theorem symmetric_second_spatial (hφ : ContDiff ℝ 4 φ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) (x v : R3) :
    |φ (x + v) + φ (x - v) - 2 * φ x| ≤ M * ‖v‖ ^ 2 := by
  let f := fun t : ℝ ↦ φ (x + t • v)
  have hf : ContDiff ℝ 4 f := by unfold f; fun_prop
  have hb (t : ℝ) : ‖iteratedDeriv 2 f t‖ ≤ M * ‖v‖ ^ 2 := by
    unfold f
    rw [derivative_along_line hφ _ _ _ (by decide : 2 ≤ 4)]
    refine ((iteratedFDeriv ℝ 2 φ (x + t • v)).le_opNorm _).trans ?_
    simpa using mul_le_mul_of_nonneg_right (hM (x + t • v)) (sq_nonneg ‖v‖)
  simpa only [f, one_smul, neg_smul, zero_smul, add_zero, sub_eq_add_neg] using
    symmetric_second_bound hf hb

theorem gridMean_quadrature (hh : 0 < h) (hk : R + 2 * h ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ M) :
    |gridMean k h φ - (∫ x, φ x) / (((k : ℝ) + 1) * h) ^ 3| ≤ 2 * M * h ^ 2 := by
  let A := cell h (center k)
  let N := (Fintype.card (Cube k) : ℝ)
  let T := ∑ i : Cube k, φ (grid h i)
  let P := fun u ↦ ∑ i : Cube k, φ (grid h i + u)
  let Q := fun u ↦ ∑ i : Cube k, φ (grid h i - u)
  have hN : 0 < N := by unfold N; positivity
  have hM₀ := (norm_nonneg _).trans (hM 0)
  have hV : volume.real A = h ^ 3 := by
    rw [measureReal_def, volume_cell, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]
  have hfin : volume A ≠ ⊤ := by unfold A; rw [volume_cell]; finiteness
  have hi := hφ.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hiP : IntegrableOn P A volume :=
    integrable_finsetSum _ fun i _ ↦ (hi.comp_add_left (grid h i)).restrict
  have hiQ : IntegrableOn Q A volume :=
    integrable_finsetSum _ fun i _ ↦ (hi.comp_sub_left (grid h i)).restrict
  have heP : (∫ u in A, P u) = ∫ x, φ x :=
    integral_shifted_samples hh (show R ≤ (↑(k / 2) : ℝ) * h by linarith) hs hi
  have heQ : (∫ u in A, Q u) = ∫ x, φ x := integral_shifted_samples_neg hh hk hs hi
  have hb : ∀ᵐ u ∂volume.restrict A, ‖P u + Q u - 2 * T‖ ≤ N * (4 * M * h ^ 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_cell h (center k))] with u hu
    have hu' := cell_distance hh hu
    rw [grid_center, zero_sub, norm_neg] at hu'
    unfold P Q T
    rw [Real.norm_eq_abs, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Cube k, 4 * M * h ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ (symmetric_second_spatial hφ hM _ u).trans ?_
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu' 2)
          hM₀).trans_eq (by ring)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hiPQ : IntegrableOn (fun u ↦ P u + Q u) A volume := hiP.add hiQ
  have he : ‖∫ u in A, P u + Q u - 2 * T‖ ≤ ∫ _ in A, N * (4 * M * h ^ 2) :=
    norm_integral_le_of_norm_le (integrableOn_const hfin) hb
  rw [Real.norm_eq_abs, integral_sub hiPQ (integrableOn_const (C := 2 * T) hfin),
    integral_add hiP hiQ, heP, heQ, setIntegral_const, setIntegral_const, hV,
    smul_eq_mul, smul_eq_mul] at he
  have heN : (((k : ℝ) + 1) * h) ^ 3 = N * h ^ 3 := by
    rw [mul_pow]
    unfold N
    rw [cube_card]
    push_cast
    rfl
  rw [heN]
  change |T / N - (∫ x, φ x) / (N * h ^ 3)| ≤ _
  rw [show T / N - (∫ x, φ x) / (N * h ^ 3) =
    (T * h ^ 3 - (∫ x, φ x)) / (N * h ^ 3) by field_simp, abs_div,
    abs_of_pos (by positivity : 0 < N * h ^ 3), div_le_iff₀ (by positivity)]
  rw [abs_le] at he ⊢
  constructor <;> linarith

end SeedCore.V5.B8Delta

import SeedCore.V5.Green.B8RiemannTorus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniform bound on the outer part of a periodic box

The rescaled symbol L(k) = N² λ(k) has bounded second differences in each
coordinate. Convexity of the reciprocal controls the positive part of the
second difference of 1/L by C/L². Its negative part has the same total mass.
The omitted mode and its neighbors are handled separately.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

def tailWeight (ξ : Freq) : ℝ := ((1 + ‖ξ‖) ^ 4)⁻¹

def tailMass : ℝ := ∫ ξ : Freq, tailWeight ξ

theorem tailWeight_integrable : Integrable tailWeight := by
  have hd : (Module.finrank ℝ Freq : ℝ) < (↑(4 : ℕ) : ℝ) := by norm_num [Freq]
  have hi := integrable_one_add_norm (μ := (volume : Measure Freq)) hd
  refine hi.congr (Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(↑(4 : ℕ) : ℝ)) = tailWeight x
  rw [tailWeight, Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem tailWeight_nonneg (ξ : Freq) : 0 ≤ tailWeight ξ := by unfold tailWeight; positivity

theorem tailMass_nonneg : 0 ≤ tailMass := integral_nonneg tailWeight_nonneg

variable {N : ℕ}

/-- Spectral coefficient of N times the Green function. -/
def coeff (k : Grid N) : ℝ := ((N : ℝ) ^ 2 * eigenvalue k)⁻¹

def diffCoeff [NeZero N] (e k : Grid N) : ℝ := 2 * coeff k - coeff (k + e) - coeff (k - e)

theorem coeff_nonneg (k : Grid N) : 0 ≤ coeff k :=
  inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (symbol_nonneg _))

theorem square_on_cell {ξ : Freq} {k : Grid N} (h : ξ ∈ cell k) :
    (((N : ℝ) ^ 2 * symbol (node k))⁻¹) ^ 2 ≤ tailWeight ((N : ℝ) • ξ) := by
  by_cases hk : node k = 0
  · rw [hk, symbol_zero, mul_zero, inv_zero, zero_pow (by decide : 2 ≠ 0)]
    exact tailWeight_nonneg _
  have hn : (0 : ℝ) < N := by exact_mod_cast side_pos k
  have hm := (div_le_iff₀ hn).mp (mesh_le_node hk)
  have he : 1 + ‖(N : ℝ) • ξ‖ ≤ 4 * N * ‖node k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn]
    linarith [mul_le_mul_of_nonneg_left (norm_le_twice_node h hk) hn.le]
  have hs : (1 + ‖(N : ℝ) • ξ‖) ^ 2 ≤ (N : ℝ) ^ 2 * symbol (node k) := by
    refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
    linarith [mul_le_mul_of_nonneg_left (symbol_lower (node_mem_zone k)) (sq_nonneg (N : ℝ))]
  rw [inv_pow, tailWeight]
  apply inv_anti₀ (by positivity)
  simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hs 2

variable [NeZero N]

theorem coeff_square_sum (N : ℕ) [NeZero N] : ∑ k : Grid N, coeff k ^ 2 ≤ tailMass := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let f (ξ : Freq) : ℂ := ↑((((N : ℝ) ^ 2 * symbol ξ)⁻¹) ^ 2)
  have hi := interpolate_integrable N f
  have hj := tailWeight_integrable.comp_smul hn.ne'
  have he : (∫ ξ in zone, (interpolate N f ξ).re) =
      ((N : ℝ) ^ 3)⁻¹ * ∑ k : Grid N, coeff k ^ 2 := by
    refine (integral_re hi).trans ?_
    change (∫ ξ in zone, interpolate N f ξ).re =
      ((N : ℝ) ^ 3)⁻¹ * ∑ k : Grid N, coeff k ^ 2
    rw [integral_interpolate]
    have heq : (∑ k : Grid N, f (node k)) = ↑(∑ k : Grid N, coeff k ^ 2) := by
      rw [Complex.ofReal_sum]
      exact Fintype.sum_equiv (Equiv.subRight (middle N)) _ _ fun k => by
        change f (node k) = ↑(coeff (k - middle N) ^ 2)
        simp only [f, symbol_node_raw, coeff]
    rw [heq, one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((N : ℝ) ^ 3)⁻¹)
  rw [← he]
  calc
    _ ≤ ∫ ξ in zone, tailWeight ((N : ℝ) • ξ) := by
      refine integral_mono_ae hi.re hj.integrableOn ?_
      filter_upwards [ae_restrict_mem zone_measurable] with ξ h
      obtain ⟨k, hk⟩ := exists_cell (NeZero.pos N) h
      rw [interpolate_on_cell _ hk]
      simp only [f, Complex.ofReal_re]
      exact square_on_cell hk
    _ ≤ ∫ ξ, tailWeight ((N : ℝ) • ξ) :=
      setIntegral_le_integral hj (Eventually.of_forall fun _ => tailWeight_nonneg _)
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume tailWeight (N : ℝ) (hR := hn.le),
        smul_eq_mul, show Module.finrank ℝ Freq = 3 by simp [Freq]]
      rfl

theorem character_add_left (k e y : Grid N) :
    character (k + e) y = character k y * character e y := by
  rw [character_symm, character_add, character_symm y k, character_symm y e]

theorem character_norm (k y : Grid N) : ‖character k y‖ = 1 := by
  simpa only [wave_raw, wrap_indices] using wave_norm (indices y) (raw k)

theorem character_re_le (k y : Grid N) : (character k y).re ≤ 1 :=
  (Complex.re_le_norm _).trans_eq (character_norm k y)

theorem eigenvalue_translate (k e : Grid N) :
    eigenvalue (k + e) + eigenvalue (k - e) - 2 * eigenvalue k ≤ 2 * eigenvalue e := by
  simp only [eigenvalue_char, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [sub_eq_add_neg k, character_add_left, character_neg_left, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  linarith [mul_nonneg (sub_nonneg.mpr (character_re_le k (wrap N (axis i))))
    (sub_nonneg.mpr (character_re_le e (wrap N (axis i))))]

theorem eigenvalue_frequency (x : Site) :
    eigenvalue (wrap N x) = symbol (frequency N x) := by
  simp only [eigenvalue_char, symbol_wave, wave_frequency]

theorem eigenvalue_axis_le (N : ℕ) [NeZero N] (i : Fin 3) :
    (N : ℝ) ^ 2 * eigenvalue (wrap N (axis i)) ≤ 64 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have he : (∑ j, frequency N (axis i) j ^ 2) = (1 / (N : ℝ)) ^ 2 := by
    simp [frequency, axis, Pi.single_apply, ite_div]
  rw [eigenvalue_frequency]
  refine (mul_le_mul_of_nonneg_left (symbol_upper _) (sq_nonneg (N : ℝ))).trans ?_
  rw [he, show (N : ℝ) ^ 2 * (4 * π ^ 2 * (1 / N) ^ 2) = 4 * π ^ 2 by field_simp]
  nlinarith [Real.pi_le_four, Real.pi_pos]

omit [NeZero N] in
theorem reciprocal_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a⁻¹ - b⁻¹ ≤ (b - a) * (a⁻¹) ^ 2 := by
  field_simp
  nlinarith [sq_nonneg (a - b)]

theorem diffCoeff_near (e k : Grid N) (hk : k ≠ 0)
    (hsmall : (N : ℝ) ^ 2 * eigenvalue k ≤ 64) :
    diffCoeff e k ≤ 128 * coeff k ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpos := eigenvalue_pos hk
  have hc : 2 * coeff k ≤ 128 * coeff k ^ 2 := by
    unfold coeff
    field_simp
    linarith
  unfold diffCoeff
  linarith [coeff_nonneg (k + e), coeff_nonneg (k - e)]

theorem diffCoeff_le (e k : Grid N) (he : (N : ℝ) ^ 2 * eigenvalue e ≤ 64) :
    diffCoeff e k ≤ 128 * coeff k ^ 2 := by
  by_cases hk : k = 0
  · have hc : coeff k = 0 := by simp [coeff, hk, eigenvalue_zero]
    rw [diffCoeff, hc]
    linarith [coeff_nonneg (k + e), coeff_nonneg (k - e)]
  by_cases hp : k + e = 0
  · apply diffCoeff_near e k hk
    rwa [eq_neg_of_add_eq_zero_left hp, eigenvalue_neg]
  by_cases hm : k - e = 0
  · exact diffCoeff_near e k hk (by rwa [sub_eq_zero.mp hm])
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpos {j : Grid N} (hj : j ≠ 0) : 0 < (N : ℝ) ^ 2 * eigenvalue j :=
    mul_pos (sq_pos_of_pos hn) (eigenvalue_pos hj)
  have h := mul_le_mul_of_nonneg_left (eigenvalue_translate k e) (sq_nonneg (N : ℝ))
  have ht : (N : ℝ) ^ 2 * eigenvalue (k + e) - (N : ℝ) ^ 2 * eigenvalue k +
      ((N : ℝ) ^ 2 * eigenvalue (k - e) - (N : ℝ) ^ 2 * eigenvalue k) ≤ 128 := by
    linarith
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (coeff k))
  unfold coeff at hh
  unfold diffCoeff coeff
  linarith [reciprocal_tangent (hpos hk) (hpos hp), reciprocal_tangent (hpos hk) (hpos hm)]

theorem diffCoeff_abs_sum (e : Grid N) (he : (N : ℝ) ^ 2 * eigenvalue e ≤ 64) :
    ∑ k, |diffCoeff e k| ≤ 256 * tailMass := by
  have hz : (∑ k, diffCoeff e k) = 0 := by
    simp only [diffCoeff, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hp : (∑ k, coeff (k + e)) = ∑ k, coeff k := Equiv.sum_comp (Equiv.addRight e) coeff
    have hm : (∑ k, coeff (k - e)) = ∑ k, coeff k := Equiv.sum_comp (Equiv.subRight e) coeff
    rw [hp, hm]
    ring
  calc
    _ ≤ ∑ k, (256 * coeff k ^ 2 - diffCoeff e k) := by
      refine Finset.sum_le_sum fun k _ => abs_le.mpr ⟨?_, ?_⟩
      · linarith [sq_nonneg (coeff k)]
      · linarith [diffCoeff_le e k he]
    _ = 256 * ∑ k : Grid N, coeff k ^ 2 := by
      rw [Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (coeff_square_sum N) (by norm_num)

theorem coeff_fourier (y : Grid N) :
    (∑ k, (coeff k : ℂ) * character k y) = (N : ℂ) * torusGreen N y := by
  rw [torusGreen_all, ← mul_assoc, Finset.mul_sum]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    mul_inv, show (N : ℂ) * (1 / (N : ℂ) ^ 3) = ((N : ℂ) ^ 2)⁻¹ by field_simp]
  ring

theorem coeff_fourier_translate (y e : Grid N) :
    (∑ k, (coeff (k + e) : ℂ) * character k y) =
      (∑ k, (coeff k : ℂ) * character k y) * character (-e) y := by
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight e) _ _ fun k => ?_
  change (coeff (k + e) : ℂ) * character k y =
    (coeff (k + e) : ℂ) * character (k + e) y * character (-e) y
  rw [mul_assoc, ← character_add_left, add_neg_cancel_right]

theorem diffCoeff_fourier (y e : Grid N) :
    (∑ k, (diffCoeff e k : ℂ) * character k y) =
      (↑(2 - 2 * (character e y).re : ℝ) : ℂ) * ((N : ℂ) * torusGreen N y) := by
  rw [Complex.ofReal_sub, ← Complex.add_conj, Complex.ofReal_ofNat]
  have hsub (k : Grid N) : k - e = k + -e := sub_eq_add_neg _ _
  simp only [diffCoeff, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hsub]
  rw [coeff_fourier_translate, coeff_fourier_translate, neg_neg, character_neg_left, coeff_fourier]
  ring

theorem axis_character_cos (x : Site) (i : Fin 3) :
    2 - 2 * (character (wrap N (axis i)) (wrap N x)).re =
      4 * Real.sin (π * ((x i : ℝ) / N)) ^ 2 := by
  rw [character_symm, ← wave_frequency, wave_axis, Complex.exp_ofReal_mul_I_re,
    frequency, mul_assoc, Real.cos_two_mul_eq_one_sub]
  ring

/-- Uniform in N and in all sites with one coordinate in the outer quarter. -/
theorem torusGreen_shell_bound (x : Site) {i : Fin 3} (hl : (N : ℝ) / 4 ≤ |(x i : ℝ)|)
    (hu : |(x i : ℝ)| ≤ (N : ℝ) / 2) :
    ‖(N : ℂ) * torusGreen N (wrap N x)‖ ≤ 256 * tailMass := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let e := wrap N (axis i)
  let y := wrap N x
  have hc : 1 ≤ 2 - 2 * (character e y).re := by
    rw [axis_character_cos]
    have hu' : |(x i : ℝ) / N| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
      linarith
    have hl' : 1 / 4 ≤ |(x i : ℝ) / N| := by
      rw [abs_div, abs_of_pos hn, le_div_iff₀ hn]
      linarith
    have hs := pow_le_pow_left₀ (by norm_num) hl' 2
    rw [sq_abs] at hs
    linarith [axis_lower hu']
  calc
    _ ≤ (2 - 2 * (character e y).re) * ‖(N : ℂ) * torusGreen N y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hc
    _ = ‖∑ k, (diffCoeff e k : ℂ) * character k y‖ := by
      rw [diffCoeff_fourier, norm_mul (↑(2 - 2 * (character e y).re : ℝ) : ℂ),
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hc)]
    _ ≤ ∑ k, ‖(diffCoeff e k : ℂ) * character k y‖ := norm_sum_le _ _
    _ ≤ _ := by
      simp only [norm_mul, character_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact diffCoeff_abs_sum e (eigenvalue_axis_le N i)

end SeedCore.V5.B8Riemann

end

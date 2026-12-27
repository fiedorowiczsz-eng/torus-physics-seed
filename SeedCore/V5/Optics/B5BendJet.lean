import SeedCore.V5.Optics.B5BendBranch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Pointwise second order error on a bent ray

Use z = m/r, v = n(r), d = -r n'(r), u = z/v.  The normalization m
may absorb a bound on the model parameters.  The straight line samples
at z = u, whereas the bent ray samples at z = u v and has Jacobian 1/(v-d).
-/

noncomputable section

namespace SeedCore.V5.B5Bend

/-- Estimates for the index and its radial derivative, with explicit constants.
Here c is twice the coefficient of z² in the index. -/
structure Jet (a c z v d : ℝ) : Prop where
  ha : |a| ≤ 1
  hc : |c| ≤ 1
  hz : 0 ≤ z
  small : z ≤ 1 / 4
  bottom : 1 ≤ v
  top : v ≤ 1 + 4 / 3 * z
  grad : |d| ≤ 2 * z
  index_lin : |v - 1 - a * z| ≤ 2 * z ^ 2
  grad_lin : |d - a * z| ≤ 4 * z ^ 2
  grad_quad : |d - (a * z + c * z ^ 2)| ≤ 20 * z ^ 3

namespace Jet

variable {a c z v d : ℝ} (J : Jet a c z v d)

include J

theorem denom : 1 / 2 ≤ v - d ∧ v - d ≤ 2 := by
  obtain ⟨hl, hh⟩ := abs_le.mp J.grad
  constructor <;> linarith [J.small, J.top, J.bottom]

theorem flat : |v - d - 1| ≤ 6 * z ^ 2 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp J.index_lin
  obtain ⟨h₃, h₄⟩ := abs_le.mp J.grad_lin
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem jacobian : |d / (v - d) - d| ≤ 24 * z ^ 3 := by
  have hp : 0 < v - d := by linarith [J.denom.1]
  rw [show d / (v - d) - d = -(d * (v - d - 1)) / (v - d) by
      field_simp; ring,
    abs_div, abs_neg, abs_mul, abs_of_pos hp, div_le_iff₀ hp]
  calc
    |d| * |v - d - 1| ≤ 2 * z * (6 * z ^ 2) :=
      mul_le_mul J.grad J.flat (abs_nonneg _) (by linarith [J.hz])
    _ = 24 * z ^ 3 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left J.denom.1 (by have := J.hz; positivity)

theorem displaced {u : ℝ} (hu : 0 ≤ u) (he : z = u * v) :
    u ≤ z ∧ z ≤ 4 / 3 * u ∧ z - u ≤ 2 * z ^ 2 := by
  have huv := mul_le_mul_of_nonneg_left J.bottom hu
  have hv : v ≤ 4 / 3 := by linarith [J.top, J.small]
  have h₁ : u ≤ z := by linarith
  have h₂ : z ≤ 4 / 3 * u := by linarith [mul_le_mul_of_nonneg_left hv hu]
  refine ⟨h₁, h₂, ?_⟩
  have hz := J.hz
  nlinarith [mul_le_mul_of_nonneg_left J.top hu, mul_le_mul_of_nonneg_right h₁ hz]

theorem shifted_linear {u : ℝ} (hu : 0 ≤ u) (he : z = u * v) :
    |a * z - (a * u + a ^ 2 * u ^ 2)| ≤ 4 * z ^ 3 := by
  obtain ⟨hul, _, hgap⟩ := J.displaced hu he
  have h₁ : |a * (z - u)| ≤ 2 * z ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hul)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hul) J.ha).trans hgap
  have h₂ : |v - 1 - a * u| ≤ 4 * z ^ 2 := by
    rw [show v - 1 - a * u = v - 1 - a * z + a * (z - u) by ring]
    exact (abs_add_le _ _).trans ((add_le_add J.index_lin h₁).trans (by linarith))
  have hid : a * z - (a * u + a ^ 2 * u ^ 2) = a * u * (v - 1 - a * u) := by
    linear_combination a * he
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hu]
  exact (mul_le_mul ((mul_le_of_le_one_left hu J.ha).trans hul) h₂ (abs_nonneg _) J.hz).trans
    (by linarith)

theorem shifted_square {u : ℝ} (hu : 0 ≤ u) (he : z = u * v) :
    |c * z ^ 2 - c * u ^ 2| ≤ 4 * z ^ 3 := by
  obtain ⟨hul, _, hgap⟩ := J.displaced hu he
  have hz := J.hz
  rw [show c * z ^ 2 - c * u ^ 2 = c * ((z - u) * (z + u)) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hul) (add_nonneg hz hu))]
  apply (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hul) (add_nonneg hz hu)) J.hc).trans
  exact (mul_le_mul hgap (show z + u ≤ 2 * z by linarith) (add_nonneg hz hu)
    (by positivity)).trans (by linarith)

/-- In particular, even a strictly linear radial index gives a quadratic bending term. -/
theorem bent {u : ℝ} (hu : 0 ≤ u) (he : z = u * v) :
    |d / (v - d) - (a * u + (a ^ 2 + c) * u ^ 2)| ≤ 128 * u ^ 3 := by
  have hp := pow_le_pow_left₀ J.hz (J.displaced hu he).2.1 3
  have h := abs_le.mp J.jacobian
  have hi := abs_le.mp J.grad_quad
  have hj := abs_le.mp (J.shifted_linear hu he)
  have hk := abs_le.mp (J.shifted_square hu he)
  have h₃ : 0 ≤ u ^ 3 := by positivity
  apply abs_le.mpr
  constructor <;> linarith [h.1, h.2, hi.1, hi.2, hj.1, hj.2, hk.1, hk.2]

end Jet
end SeedCore.V5.B5Bend
end

/-!
# Exact integrals and a uniform remainder estimate on the whole line

The dimensionless straight-line variable is x/b. The bent coordinate q has
the same integration range but does not equal x/b on a general ray.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_BargmannCounterexampleAndOpticsLink

theorem first_moment :
    Integrable (fun q => weight q / scale q) ∧ (∫ q, weight q / scale q) = 2 := by
  have he : (fun q => weight q / scale q) = deflectionIntegrand 0 1 1 := by
    funext q
    rw [weight_eq, deflectionIntegrand]
    norm_num [scale, add_comm (q ^ 2) 1]; ring
  rw [he]
  refine ⟨deflectionIntegrand_integrable 0 1 zero_lt_one, ?_⟩
  rw [deflection_integral_univ 0 1 zero_lt_one]
  norm_num

theorem weight_sq_int : Integrable (fun q => weight q ^ 2) := by
  refine weight_int.mono' (weight_int.aestronglyMeasurable.pow 2) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  have hw : weight q ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg q] : 1 ≤ 1 + q ^ 2)
  exact mul_le_of_le_one_left (weight_pos q).le hw

theorem second_moment : (∫ q, weight q ^ 2) = π / 2 := by
  let f := fun q : ℝ => q / (1 + q ^ 2)
  have hd (q : ℝ) : HasDerivAt f (2 * weight q ^ 2 - weight q) q := by
    have hh := (hasDerivAt_pow 2 q).const_add (1 : ℝ)
    refine ((hasDerivAt_id q).div hh (by positivity)).congr_deriv ?_
    simp only [id_eq, weight]
    norm_num
    field_simp
    ring
  have hl {l : Filter ℝ} (h : Tendsto (fun q : ℝ => q⁻¹) l (𝓝 0)) :
      Tendsto f l (𝓝 0) := by
    have hh := h.div ((h.pow 2).const_add 1) (by norm_num)
    simp only [zero_div] at hh
    refine hh.congr fun q => ?_
    change q⁻¹ / (1 + q⁻¹ ^ 2) = q / (1 + q ^ 2)
    by_cases hq : q = 0
    · simp [hq]
    · field_simp
      ring
  have hi := weight_sq_int.const_mul 2
  have h := integral_of_hasDerivAt_of_tendsto hd (hi.sub weight_int)
    (hl tendsto_inv_atBot_zero) (hl tendsto_inv_atTop_zero)
  rw [integral_sub hi weight_int, integral_const_mul, weight_integral] at h
  linarith

def profile (a c ε q : ℝ) : ℝ :=
  (a * ε) * (weight q / scale q) + (c * ε ^ 2) * weight q ^ 2

def expansion (a c ε : ℝ) : ℝ := 2 * a * ε + π / 2 * c * ε ^ 2

theorem profile_eq (a c ε q : ℝ) :
    profile a c ε q = weight q * (a * (ε / scale q) + c * (ε / scale q) ^ 2) := by
  rw [profile, weight_eq]
  ring

theorem profile_int (a c ε : ℝ) : Integrable (profile a c ε) :=
  (first_moment.1.const_mul _).add (weight_sq_int.const_mul _)

theorem profile_integral (a c ε : ℝ) :
    (∫ q, profile a c ε q) = expansion a c ε := by
  unfold profile expansion
  rw [integral_add (first_moment.1.const_mul (a * ε)) (weight_sq_int.const_mul (c * ε ^ 2)),
    integral_const_mul, integral_const_mul, first_moment.2, second_moment]
  ring

theorem integrated_error {g : ℝ → ℝ} {a c ε C : ℝ} (hg : Integrable g)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : ∀ q, |g q - profile a c ε q| ≤ weight q * (C * (ε / scale q) ^ 3)) :
    |(∫ q, g q) - expansion a c ε| ≤ π / 2 * C * ε ^ 3 := by
  rw [← profile_integral, ← integral_sub hg (profile_int a c ε), ← Real.norm_eq_abs]
  have hi := weight_sq_int.const_mul (C * ε ^ 3)
  have hmajor : ∀ q, ‖g q - profile a c ε q‖ ≤ C * ε ^ 3 * weight q ^ 2 := by
    intro q
    rw [Real.norm_eq_abs]
    apply (h q).trans
    rw [weight_eq]
    have hs := scale_pos q
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (one_le_scale q)
      (show 0 ≤ C * ε ^ 3 by positivity)]
  have he := norm_integral_le_of_norm_le hi (Eventually.of_forall hmajor)
  rw [integral_const_mul, second_moment] at he
  exact he.trans_eq (by ring)

end SeedCore.V5.B5Bend
end

/-!
# Explicit uniform estimates for the three optical indices

The normalization is z = m/r. In the PPN model a m = (1+γ) GM and
h m = 2 GM. For Schwarzschild m = 2 M and the coordinate is isotropic.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

theorem weak_jet {a z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 4) :
    Jet a 0 z (1 + a * z) (a * z) := by
  have haz : 0 ≤ a * z := mul_nonneg ha hz
  have hh : a * z ≤ z := mul_le_of_le_one_left hz ha'
  refine ⟨by rwa [abs_of_nonneg ha], by norm_num, hz, hz', by linarith, by linarith,
    by rw [abs_of_nonneg haz]; linarith, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, sub_self, abs_zero]; positivity
  · rw [sub_self, abs_zero]; positivity
  · simp only [zero_mul, add_zero, sub_self, abs_zero]; positivity

private theorem ppn_index {a h z v : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 4)
    (hv : 0 ≤ v) (he : (v ^ 2 - 1) * (1 - h * z) = 2 * a * z) :
    1 ≤ v ∧ v ≤ 1 + 4 / 3 * z ∧ |v - 1 - a * z| ≤ 2 * z ^ 2 := by
  have hw := mul_le_of_le_one_left hz hh'
  have hw₀ := mul_nonneg hh hz
  have haz := mul_le_of_le_one_left hz ha'
  have hp := mul_nonneg ha hz
  have hden : 0 < 1 - h * z := by linarith
  have hsq : 0 ≤ v ^ 2 - 1 :=
    nonneg_of_mul_nonneg_left (show 0 ≤ (v ^ 2 - 1) * (1 - h * z) by linarith) hden
  have hl : 1 ≤ v := by nlinarith
  let T := (v + 1) * (1 - h * z)
  have ht : 3 / 2 ≤ T := by
    dsimp only [T]
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ v + 1 by linarith) hden.le]
  have hid : (v - 1) * T = 2 * a * z := by dsimp only [T]; linear_combination he
  have hv' : v ≤ 1 + 4 / 3 * z := by
    nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hl)]
  have he' : |2 - T| ≤ 2 * z := by
    dsimp only [T]
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ v + 1 by linarith) hw₀]
    · nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ v + 1 by linarith) hden.le]
  refine ⟨hl, hv', ?_⟩
  have hhT : (v - 1 - a * z) * T = a * z * (2 - T) := by linear_combination hid
  calc
    |v - 1 - a * z| ≤ |v - 1 - a * z| * |T| :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith [le_abs_self T])
    _ = a * z * |2 - T| := by rw [← abs_mul, hhT, abs_mul, abs_of_nonneg hp]
    _ ≤ z * (2 * z) := mul_le_mul haz he' (abs_nonneg _) hz
    _ = _ := by ring

private theorem ppn_denom {a h z v : ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 4)
    (hl : 1 ≤ v) (hu : v ≤ 1 + 4 / 3 * z) (hi : |v - 1 - a * z| ≤ 2 * z ^ 2) :
    let T := (1 - h * z) ^ 2 * v
    1 / 2 ≤ T ∧ |1 - T| ≤ 2 * z ∧ |T - 1 + (2 * h - a) * z| ≤ 6 * z ^ 2 := by
  intro T
  have hw := mul_le_of_le_one_left hz hh'
  have hw₀ := mul_nonneg hh hz
  have hv : 0 ≤ v := by linarith
  have ht : (1 - h * z) ^ 2 ≤ T := le_mul_of_one_le_right (sq_nonneg _) hl
  have ht' : T ≤ v := mul_le_of_le_one_left hv (by nlinarith)
  have hs : 1 / 2 ≤ T := by nlinarith [sq_nonneg (1 / 4 - h * z)]
  have he : |1 - T| ≤ 2 * z := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (h * z)]
  refine ⟨hs, he, ?_⟩
  have hp : h * z * (v - 1) ≤ z * (4 / 3 * z) :=
    mul_le_mul hw (by linarith) (by linarith) hz
  have hq : (h * z) ^ 2 * v ≤ z ^ 2 * (4 / 3) :=
    mul_le_mul (pow_le_pow_left₀ hw₀ hw 2) (by linarith) hv (sq_nonneg _)
  have hid : T - 1 + (2 * h - a) * z =
      v - 1 - a * z - 2 * (h * z * (v - 1)) + (h * z) ^ 2 * v := by
    dsimp only [T]; ring
  rw [hid]
  have h₁ := mul_nonneg hw₀ (sub_nonneg.mpr hl)
  have h₂ := mul_nonneg (sq_nonneg (h * z)) hv
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  exact abs_le.mpr ⟨by linarith [sq_nonneg z], by linarith [sq_nonneg z]⟩

theorem ppn_jet {a h z v d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 4)
    (hv : 0 ≤ v) (he : (v ^ 2 - 1) * (1 - h * z) = 2 * a * z)
    (hd : d * ((1 - h * z) ^ 2 * v) = a * z) :
    Jet a (a * (2 * h - a)) z v d := by
  obtain ⟨hl, hu, hi⟩ := ppn_index ha ha' hh hh' hz hz' hv he
  obtain ⟨ht, ht', ht''⟩ := ppn_denom hh hh' hz hz' hl hu hi
  let T := (1 - h * z) ^ 2 * v
  have hd₀ : 0 ≤ d := nonneg_of_mul_nonneg_left
    (hd.symm ▸ mul_nonneg ha hz : 0 ≤ d * T) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ht)
  have hd' : |d| ≤ 2 * z := by
    rw [abs_of_nonneg hd₀]
    linarith [mul_le_mul_of_nonneg_left ht hd₀, mul_le_of_le_one_left hz ha']
  have hc : |a * (2 * h - a)| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg ha hh]
    · nlinarith [sq_nonneg (1 - a), mul_le_of_le_one_right ha hh']
  refine ⟨by rwa [abs_of_nonneg ha], hc, hz, hz', hl, hu, hd', hi, ?_, ?_⟩
  · rw [show d - a * z = d * (1 - T) by dsimp only [T]; linear_combination hd,
      abs_mul]
    exact (mul_le_mul hd' ht' (abs_nonneg _) (by positivity)).trans (by linarith)
  · have hid : d - (a * z + a * (2 * h - a) * z ^ 2) =
        d * (-(T - 1 + (2 * h - a) * z) + (2 * h - a) * z * (1 - T)) := by
      dsimp only [T]
      linear_combination (1 + (2 * h - a) * z) * hd
    have hh₂ : |2 * h - a| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₁ : |(2 * h - a) * z * (1 - T)| ≤ 4 * z ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hz]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hh₂ hz) ht' (abs_nonneg _)
        (by positivity)).trans (by linarith)
    have h₂ : |-(T - 1 + (2 * h - a) * z) + (2 * h - a) * z * (1 - T)| ≤ 10 * z ^ 2 := by
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      exact (add_le_add ht'' h₁).trans (by linarith)
    rw [hid, abs_mul]
    exact (mul_le_mul hd' h₂ (abs_nonneg _) (by positivity)).trans (by linarith)

theorem schw_jet {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 4) :
    Jet 1 (7 / 8) z ((1 + z / 4) ^ 3 / (1 - z / 4))
      (z / 2 * (1 + z / 4) ^ 2 * (2 - z / 4) / (1 - z / 4) ^ 2) := by
  let v := (1 + z / 4) ^ 3 / (1 - z / 4)
  let d := z / 2 * (1 + z / 4) ^ 2 * (2 - z / 4) / (1 - z / 4) ^ 2
  have h : 0 < 1 - z / 4 := by linarith
  have hs : 1 / 2 ≤ (1 - z / 4) ^ 2 := by nlinarith [sq_nonneg z]
  have hv : v - 1 - z = z ^ 2 * ((7 / 16 + z / 64) / (1 - z / 4)) := by
    dsimp only [v]
    apply mul_right_cancel₀ h.ne'
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne', mul_assoc (z ^ 2), div_mul_cancel₀ _ h.ne']
    ring
  have hd : d - (z + 7 / 8 * z ^ 2) = z ^ 3 * ((3 / 8 - z / 16) / (1 - z / 4) ^ 2) := by
    dsimp only [d]
    have hp := pow_ne_zero 2 h.ne'
    apply mul_right_cancel₀ hp
    rw [sub_mul, div_mul_cancel₀ _ hp, mul_assoc (z ^ 3), div_mul_cancel₀ _ hp]
    ring
  have hi : 0 ≤ v - 1 - z ∧ v - 1 - z ≤ z ^ 2 := by
    rw [hv]
    exact ⟨by positivity, mul_le_of_le_one_right (sq_nonneg _) ((div_le_one h).mpr (by linarith))⟩
  have hj : 0 ≤ d - (z + 7 / 8 * z ^ 2) ∧ d - (z + 7 / 8 * z ^ 2) ≤ z ^ 3 := by
    rw [hd]
    exact ⟨mul_nonneg (by positivity) (div_nonneg (by linarith) (sq_nonneg _)),
      mul_le_of_le_one_right (by positivity) ((div_le_one (sq_pos_of_pos h)).mpr (by linarith))⟩
  have hzz : z ^ 2 ≤ z / 4 := by nlinarith
  have hzzz : z ^ 3 ≤ z ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_right hz' (sq_nonneg z)]
  have hd₀ : 0 ≤ d := by linarith [hj.1, sq_nonneg z]
  have hd₁ : |d| ≤ 2 * z := by rw [abs_of_nonneg hd₀]; linarith [hj.2]
  refine ⟨by norm_num, by norm_num, hz, hz', ?_, ?_, hd₁, ?_, ?_, ?_⟩
  · change 1 ≤ v
    linarith [hi.1]
  · change v ≤ _
    linarith [hi.2]
  · change |v - 1 - 1 * z| ≤ _
    rw [one_mul, abs_of_nonneg hi.1]
    linarith [hi.2, sq_nonneg z]
  · change |d - 1 * z| ≤ _
    exact abs_le.mpr ⟨by linarith [hj.1, sq_nonneg z], by linarith [hj.2, sq_nonneg z]⟩
  · change |d - (1 * z + 7 / 8 * z ^ 2)| ≤ _
    rw [one_mul, abs_of_nonneg hj.1]
    linarith [hj.2, show 0 ≤ z ^ 3 by positivity]

end SeedCore.V5.B5Bend
end

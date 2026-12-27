import SeedCore.V5.Optics.B5BendModels
import SeedCore.V5.Optics.B5BendRay
import Mathlib.Analysis.Asymptotics.Defs

set_option autoImplicit false

/-!
# Deflection in SEED conventions

In these statements the left hand side integrates the actual derivative of
the tangent along arclength. The Born terms use the original SEED functions.
Each family of rays is inhabited by the construction in B5BendExistence.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_BargmannCounterexampleAndOpticsLink
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

section Coefficients

theorem ppn_expansion (γ M : ℝ) {b : ℝ} (hb : 0 < b) :
    expansion (ppnA γ) (ppnA γ ^ 2 + ppnC γ) (paramScale γ * M / b) =
      2 * (1 + γ) * M / b + 2 * π * (1 + γ) * (M / b) ^ 2 := by
  unfold expansion ppnC ppnA ppnH
  field_simp [(param_pos γ).ne']
  ring

theorem straight_expansion (γ M : ℝ) {b : ℝ} (hb : 0 < b) :
    expansion (ppnA γ) (ppnC γ) (paramScale γ * M / b) =
      2 * (1 + γ) * M / b + π / 2 * ((1 + γ) * (3 - γ)) * (M / b) ^ 2 := by
  unfold expansion ppnC ppnA ppnH
  field_simp [(param_pos γ).ne']
  ring

theorem weak_expansion (γ M : ℝ) {b : ℝ} (hb : 0 < b) :
    expansion (ppnA γ) (ppnA γ ^ 2 + 0) (paramScale γ * M / b) =
      2 * (1 + γ) * M / b + π / 2 * (1 + γ) ^ 2 * (M / b) ^ 2 := by
  unfold expansion ppnA
  field_simp [(param_pos γ).ne']
  ring

end Coefficients

section PPN

variable {γ M b : ℝ} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hb : 0 < b)
  (hw : 8 * (paramScale γ * M) ≤ b)

/-- The linearized index still yields a quadratic term along its Fermat ray. -/
theorem weak_exact (P : Ray (weak_model hγ hM hb hw).outer) :
    |(∫ s, P.rate s) - ((∫ x, deflectionIntegrand γ M b x) +
      π / 2 * (1 + γ) ^ 2 * (M / b) ^ 2)| ≤ 64 * π * (paramScale γ * (M / b)) ^ 3 := by
  rw [P.rotation_integral.2, deflection_integral_univ γ M hb, ← weak_expansion γ M hb]
  exact (weak_model hγ hM hb hw).exact_estimate.trans_eq (by ring)

/-- Absolute remainder against the original first Born integral. -/
theorem ppn_born (P : Ray (ppn_model hγ hM hb hw).outer) :
    |(∫ s, P.rate s) - (∫ x, deflectionIntegrand γ M b x)| ≤
      9 * π * (paramScale γ * (M / b)) ^ 2 := by
  have he : 2 * (1 + γ) * M / b = 2 * ppnA γ * (paramScale γ * M / b) := by
    rw [mul_assoc 2 (ppnA γ), ppnA_eq]; ring
  rw [P.rotation_integral.2, deflection_integral_univ γ M hb, he]
  exact (ppn_model hγ hM hb hw).born_estimate.trans_eq (by ring)

/-- The PPN square root evaluated along the actual ray. -/
theorem ppn_exact (P : Ray (ppn_model hγ hM hb hw).outer) :
    |(∫ s, P.rate s) - (2 * (1 + γ) * M / b +
      2 * π * (1 + γ) * (M / b) ^ 2)| ≤ 64 * π * (paramScale γ * (M / b)) ^ 3 := by
  rw [P.rotation_integral.2, ← ppn_expansion γ M hb]
  exact (ppn_model hγ hM hb hw).exact_estimate.trans_eq (by ring)

include hγ hM hb hw in
theorem ppn_straight :
    |(∫ x, deflectionFullIntegrand γ M b x) - (2 * (1 + γ) * M / b +
      π / 2 * ((1 + γ) * (3 - γ)) * (M / b) ^ 2)| ≤
      10 * π * (paramScale γ * (M / b)) ^ 3 := by
  rw [← full_density_eq, ← straight_expansion γ M hb]
  exact (ppn_model hγ hM hb hw).straight_estimate.trans_eq (by ring)

include hγ hM hb hw in
theorem ppn_straight_limit :
    Integrable (deflectionFullIntegrand γ M b) ∧
    Tendsto (deflectionFullIntegral γ M b) atTop (𝓝 (∫ x, deflectionFullIntegrand γ M b x)) := by
  have hi := (ppn_model hγ hM hb hw).straight_integrable
  rw [full_density_eq] at hi
  exact ⟨hi, intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id⟩

/-- Only the displacement of the ray and its Jacobian contribute this term. -/
theorem ppn_correction (P : Ray (ppn_model hγ hM hb hw).outer) :
    |((∫ s, P.rate s) - (∫ x, deflectionFullIntegrand γ M b x)) -
      π / 2 * (1 + γ) ^ 2 * (M / b) ^ 2| ≤ 74 * π * (paramScale γ * (M / b)) ^ 3 := by
  have he : π / 2 * (1 + γ) ^ 2 * (M / b) ^ 2 =
      π / 2 * ppnA γ ^ 2 * (paramScale γ * M / b) ^ 2 := by
    unfold ppnA
    field_simp [(param_pos γ).ne']
  rw [P.rotation_integral.2, ← full_density_eq, he]
  exact (ppn_model hγ hM hb hw).path_correction.trans_eq (by ring)

end PPN

section CommonGR
variable {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b) (hw : 16 * M ≤ b)

theorem gr_weak_region (h : 16 * M ≤ b) : 8 * (paramScale 1 * M) ≤ b := by
  norm_num [paramScale]
  linarith

theorem ppn_one_exact (P : Ray (ppn_model (by norm_num : (-1 : ℝ) ≤ 1) hM hb
    (gr_weak_region hw)).outer) :
    |(∫ s, P.rate s) - (4 * M / b + 4 * π * (M / b) ^ 2)| ≤ 512 * π * (M / b) ^ 3 := by
  have h := ppn_exact (by norm_num : (-1 : ℝ) ≤ 1) hM hb (gr_weak_region hw) P
  norm_num [paramScale] at h
  convert h using 1
  · exact congrArg abs (by ring)
  · ring

include hM hb hw in
theorem ppn_one_straight :
    |(∫ x, deflectionFullIntegrand 1 M b x) - (4 * M / b + 2 * π * (M / b) ^ 2)| ≤
      80 * π * (M / b) ^ 3 := by
  have h := ppn_straight (by norm_num : (-1 : ℝ) ≤ 1) hM hb (gr_weak_region hw)
  norm_num [paramScale] at h
  convert h using 1
  · exact congrArg abs (by ring)
  · ring

theorem schw_born (P : Ray (schw_model hM hb hw).outer) :
    |(∫ s, P.rate s) - (∫ x, deflectionIntegrand 1 M b x)| ≤ 36 * π * (M / b) ^ 2 := by
  rw [P.rotation_integral.2, deflection_integral_univ 1 M hb]
  have h := (schw_model hM hb hw).born_estimate
  convert h using 1
  · exact congrArg abs (by ring)
  · ring

/-- The coefficient 15π/4 is for the exact isotropic Schwarzschild index. -/
theorem schw_exact (P : Ray (schw_model hM hb hw).outer) :
    |(∫ s, P.rate s) - (4 * M / b + 15 * π / 4 * (M / b) ^ 2)| ≤
      512 * π * (M / b) ^ 3 := by
  have h := (schw_model hM hb hw).exact_estimate
  rw [P.rotation_integral.2]
  unfold expansion at h
  convert h using 1
  · exact congrArg abs (by ring)
  · ring

include hM hb hw in
theorem schw_straight :
    |(∫ x, straightDensity (schwIndexRadialDeriv M) b x) -
      (4 * M / b + 7 * π / 4 * (M / b) ^ 2)| ≤ 80 * π * (M / b) ^ 3 := by
  have h := (schw_model hM hb hw).straight_estimate
  unfold straightAngle expansion at h
  convert h using 1
  · exact congrArg abs (by ring)
  · ring

theorem schw_correction (P : Ray (schw_model hM hb hw).outer) :
    |((∫ s, P.rate s) - (∫ x, straightDensity (schwIndexRadialDeriv M) b x)) -
      2 * π * (M / b) ^ 2| ≤ 592 * π * (M / b) ^ 3 := by
  have h := (schw_model hM hb hw).path_correction
  rw [P.rotation_integral.2]
  unfold straightAngle at h
  convert h using 1
  · exact congrArg abs (by ring)
  · ring

end CommonGR
end SeedCore.V5.B5Bend
end

/-!
# Limits of the second coefficients

Arbitrary scattering families with M/b tending to zero are allowed.
No differentiability of a family of curves in the mass is used.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Real Filter MeasureTheory Topology Asymptotics
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_UnifiedEYMHPlebanski

private theorem second_limit {ι : Type*} {l : Filter ι} {f L ε : ι → ℝ} {a C : ℝ}
    (hε : Tendsto ε l (𝓝 0)) (hp : ∀ i, 0 < ε i)
    (h : ∀ i, |f i - (L i + a * ε i ^ 2)| ≤ C * ε i ^ 3) :
    Tendsto (fun i => (f i - L i) / ε i ^ 2) l (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun i => C * ε i) l (𝓝 0) := by simpa using hε.const_mul C
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro i
  have he := hp i
  rw [Real.dist_eq, show (f i - L i) / ε i ^ 2 - a =
      (f i - (L i + a * ε i ^ 2)) / ε i ^ 2 by field_simp; ring,
    abs_div, abs_of_pos (sq_pos_of_pos he), div_le_iff₀ (sq_pos_of_pos he)]
  exact (h i).trans_eq (by ring)

section Family

variable {ι : Type*} {l : Filter ι} {M b : ι → ℝ} {γ : ℝ}
  (hγ : -1 ≤ γ) (hM : ∀ i, 0 < M i) (hb : ∀ i, 0 < b i)
  (hw : ∀ i, 8 * (paramScale γ * M i) ≤ b i)
  (hs : ∀ i, 16 * M i ≤ b i) (ht : Tendsto (fun i => M i / b i) l (𝓝 0))

include ht in
theorem ppn_limits (P : ∀ i, Ray (ppn_model hγ (hM i).le (hb i) (hw i)).outer) :
    Tendsto (fun i => ((∫ s, (P i).rate s) - 2 * (1 + γ) * M i / b i) / (M i / b i) ^ 2)
      l (𝓝 (2 * π * (1 + γ))) ∧
    Tendsto (fun i => ((∫ x, deflectionFullIntegrand γ (M i) (b i) x) -
      2 * (1 + γ) * M i / b i) / (M i / b i) ^ 2)
      l (𝓝 (π / 2 * ((1 + γ) * (3 - γ)))) ∧
    Tendsto (fun i => ((∫ s, (P i).rate s) - (∫ x, deflectionFullIntegrand γ (M i) (b i) x)) /
      (M i / b i) ^ 2) l (𝓝 (π / 2 * (1 + γ) ^ 2)) := by
  have hp (i : ι) := div_pos (hM i) (hb i)
  refine ⟨second_limit (C := 64 * π * paramScale γ ^ 3) ht hp ?_,
    second_limit (C := 10 * π * paramScale γ ^ 3) ht hp ?_,
    second_limit (C := 74 * π * paramScale γ ^ 3) ht hp ?_⟩
  · intro i
    exact (ppn_exact hγ (hM i).le (hb i) (hw i) (P i)).trans_eq (by ring)
  · intro i
    exact (ppn_straight hγ (hM i).le (hb i) (hw i)).trans_eq (by ring)
  · intro i
    rw [← sub_sub]
    exact (ppn_correction hγ (hM i).le (hb i) (hw i) (P i)).trans_eq (by ring)

include ht in
theorem schw_limits (P : ∀ i, Ray (schw_model (hM i).le (hb i) (hs i)).outer) :
    Tendsto (fun i => ((∫ s, (P i).rate s) - 4 * M i / b i) / (M i / b i) ^ 2)
      l (𝓝 (15 * π / 4)) ∧
    Tendsto (fun i => ((∫ x, straightDensity (schwIndexRadialDeriv (M i)) (b i) x) -
      4 * M i / b i) / (M i / b i) ^ 2) l (𝓝 (7 * π / 4)) ∧
    Tendsto (fun i => ((∫ s, (P i).rate s) -
      (∫ x, straightDensity (schwIndexRadialDeriv (M i)) (b i) x)) / (M i / b i) ^ 2)
      l (𝓝 (2 * π)) := by
  have hp (i : ι) := div_pos (hM i) (hb i)
  refine ⟨second_limit (C := 512 * π) ht hp ?_, second_limit (C := 80 * π) ht hp ?_,
    second_limit (C := 592 * π) ht hp ?_⟩
  · exact fun i => schw_exact (hM i).le (hb i) (hs i) (P i)
  · exact fun i => schw_straight (hM i).le (hb i) (hs i)
  · intro i
    rw [← sub_sub]
    exact schw_correction (hM i).le (hb i) (hs i) (P i)

theorem ppn_born_bigO (P : ∀ i, Ray (ppn_model hγ (hM i).le (hb i) (hw i)).outer) :
    (fun i => (∫ s, (P i).rate s) - (∫ x, deflectionIntegrand γ (M i) (b i) x))
      =O[l] (fun i => (M i / b i) ^ 2) := by
  apply IsBigO.of_bound (9 * π * paramScale γ ^ 2)
  refine Eventually.of_forall fun i => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (M i / b i))]
  exact (ppn_born hγ (hM i).le (hb i) (hw i) (P i)).trans_eq (by ring)

end Family
end SeedCore.V5.B5Bend
end

/-!
# Strict comparison throughout the controlled weak-field interval

Pointwise monotonicity of the radial gradient gives a strict inequality
between the actual and straight-line integrals for every positive mass in
the stated interval, including its endpoint.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

theorem strict_integral {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x, f x < g x) : (∫ x, f x) < ∫ x, g x := by
  let F := fun x => g x - f x
  have hp (x : ℝ) : 0 < F x := sub_pos.mpr (h x)
  have he : Function.support F = univ := eq_univ_of_forall (fun x => (hp x).ne')
  have hi : 0 < ∫ x, F x := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (hg.sub hf)).2
    rw [he]
    simp
  unfold F at hi
  rwa [integral_sub hg hf, sub_pos] at hi

theorem Model.strict_path {n dn : ℝ → ℝ} {b m a c : ℝ} (H : Model n dn b m a c)
    (hindex : ∀ r, b / 2 ≤ r → 1 < n r)
    (hgrad : ∀ r, b / 2 ≤ r → 0 < -(r * dn r))
    (hden : ∀ r, b / 2 ≤ r → slope n dn r ≤ 1)
    (hdecr : ∀ r R, b / 2 ≤ r → r < R → -(R * dn R) < -(r * dn r)) :
    straightAngle dn b < H.outer.angle := by
  rw [H.straight_eq]
  apply strict_integral H.line_integrable H.outer.kernel_integrable
  intro q
  have hr : b / 2 ≤ H.outer.radius q := (H.outer.radius_gt q).le
  have hs : H.outer.radius q < b * scale q := by
    rw [← H.outer.radial_eq]
    exact lt_mul_of_one_lt_right (H.outer.radius_pos q) (hindex _ hr)
  apply mul_lt_mul_of_pos_left _ (weight_pos q)
  refine (hdecr _ _ hr hs).trans_le ?_
  rw [Outer.gain, le_div_iff₀ (H.outer.slope_pos hr)]
  exact mul_le_of_le_one_right (hgrad _ hr).le (hden _ hr)

private theorem ppn_point {z v d : ℝ} (hz : 0 < z) (hz' : z ≤ 1 / 4) (hv : 0 < v)
    (hs : v ^ 2 * (1 - z) = 1 + z) (hd : d * ((1 - z) ^ 2 * v) = z) :
    1 < v ∧ 0 < d ∧ v - d ≤ 1 ∧ d ^ 2 * ((1 - z) ^ 2 * (1 - z ^ 2)) = z ^ 2 := by
  have hh : 0 < 1 - z := by linarith
  have hh' : 0 < (1 - z) ^ 2 * v := by positivity
  have hv' : 1 + z ≤ v := by
    have h : (1 + z) ^ 2 ≤ v ^ 2 := by
      apply le_of_mul_le_mul_right _ hh
      rw [hs]
      nlinarith [sq_nonneg z, show 0 < z ^ 3 by positivity]
    nlinarith
  have hd' : 0 < d := pos_of_mul_pos_left (hd.trans_gt hz) hh'.le
  refine ⟨by linarith, hd', ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hh'
    have h₁ : v * ((1 - z) ^ 2 * v) = (1 + z) * (1 - z) := by
      linear_combination (1 - z) * hs
    rw [sub_mul, h₁, hd, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg (1 - z)),
      show 0 < z ^ 3 by positivity]
  · have h₁ : ((1 - z) ^ 2 * v) ^ 2 = (1 - z) ^ 2 * (1 - z ^ 2) := by
      linear_combination (1 - z) ^ 3 * hs
    rw [← h₁, ← mul_pow, hd]

private theorem ppn_facts {M b r : ℝ} (hM : 0 < M) (hb : 0 < b) (hw : 16 * M ≤ b)
    (hr : b / 2 ≤ r) :
    let z := 2 * M / r
    let v := opticalIndex 1 (-M / r)
    let d := -(r * opticalIndexRadialDeriv 1 M r)
    1 < v ∧ 0 < d ∧ v - d ≤ 1 ∧ d ^ 2 * ((1 - z) ^ 2 * (1 - z ^ 2)) = z ^ 2 := by
  obtain ⟨hp, hl, _, hi⟩ := ppn_regular (by norm_num : (-1 : ℝ) ≤ 1)
    hM.le hb (gr_weak_region hw) hr
  have hz : 2 * M / r ≤ 1 / 4 := (div_le_iff₀ hp).mpr (by linarith)
  refine ppn_point (by positivity : 0 < 2 * M / r) hz hi ?_ ?_
  · unfold opticalIndex
    rw [show 1 - 2 * 1 * (-M / r) = 1 + 2 * M / r by ring,
      show 1 + 2 * (-M / r) = 1 - 2 * M / r by ring,
      Real.sq_sqrt (div_pos (by positivity) hl).le, div_mul_cancel₀ _ hl.ne']
  · rw [opticalIndexRadialDeriv, show (1 : ℝ) + 1 = 2 by norm_num]
    exact ppn_ratio 2 M hp hl hi

theorem ppn_one_strict {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (hw : 16 * M ≤ b)
    (P : Ray (ppn_model (by norm_num : (-1 : ℝ) ≤ 1) hM.le hb (gr_weak_region hw)).outer) :
    (∫ x, deflectionFullIntegrand 1 M b x) < ∫ s, P.rate s := by
  rw [P.rotation_integral.2, ← full_density_eq]
  apply Model.strict_path
  · exact fun _ hr => (ppn_facts hM hb hw hr).1
  · exact fun _ hr => (ppn_facts hM hb hw hr).2.1
  · intro r hr
    simpa only [slope, sub_neg_eq_add] using (ppn_facts hM hb hw hr).2.2.1
  · intro r R hr hR
    have hp := (half_pos hb).trans_le hr
    have hz : 2 * M / r ≤ 1 / 4 := (div_le_iff₀ hp).mpr (by linarith)
    have hzz : 2 * M / R < 2 * M / r := div_lt_div_of_pos_left (by positivity) hp hR
    have hz₀ : 0 < 2 * M / R := div_pos (by positivity) (hp.trans hR)
    obtain ⟨_, hgr, _, her⟩ := ppn_facts hM hb hw hr
    obtain ⟨_, _, _, heR⟩ := ppn_facts hM hb hw (hr.trans hR.le)
    have hq := pow_lt_pow_left₀ hzz hz₀.le (by decide : 2 ≠ 0)
    have h₁ : (1 - 2 * M / r) ^ 2 ≤ (1 - 2 * M / R) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h₂ : (1 - 2 * M / r) ^ 2 * (1 - (2 * M / r) ^ 2) ≤
        (1 - 2 * M / R) ^ 2 * (1 - (2 * M / R) ^ 2) :=
      mul_le_mul h₁ (by linarith) (by nlinarith) (sq_nonneg _)
    by_contra! h
    have h₃ := pow_le_pow_left₀ hgr.le h 2
    have h₄ := mul_le_mul h₃ h₂ (mul_nonneg (sq_nonneg _) (by nlinarith)) (sq_nonneg _)
    exact hq.not_ge (her.symm.le.trans (h₄.trans heR.le))

private def schwarzGradient (t : ℝ) : ℝ :=
  2 * (t * (2 - t)) * ((1 + t) ^ 2 / (1 - t) ^ 2)

private theorem schwarz_strict {u z : ℝ} (hu : 0 < u) (h : u < z) (hz : z < 1) :
    schwarzGradient u < schwarzGradient z := by
  have h₁ : 2 * (u * (2 - u)) < 2 * (z * (2 - z)) := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2 - u - z by linarith)]
  have h₂ : (1 + u) ^ 2 / (1 - u) ^ 2 ≤ (1 + z) ^ 2 / (1 - z) ^ 2 := by
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (sq_pos_of_pos (by linarith)) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hp : 0 < 1 - u := by linarith
  have hq : 0 < 2 - z := by linarith
  have hzz := hu.trans h
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h₁ (by positivity :
      0 < (1 + u) ^ 2 / (1 - u) ^ 2))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

private theorem schwarz_facts {M r : ℝ} (hM : 0 < M) (hr : M < r) :
    1 < schwIndex M r ∧ 0 < -(r * schwIndexRadialDeriv M r) ∧
    slope (schwIndex M) (schwIndexRadialDeriv M) r ≤ 1 ∧
    -(r * schwIndexRadialDeriv M r) = schwarzGradient (M / (2 * r)) := by
  let t := M / (2 * r)
  have hp := hM.trans hr
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 := (div_lt_one (by positivity : 0 < 2 * r)).mpr (by linarith)
  have hh := sub_pos.mpr hu
  have hv : schwIndex M r = (1 + t) ^ 3 / (1 - t) := schwIndex_explicit _ _
  have hd : -(r * schwIndexRadialDeriv M r) = schwarzGradient t := by
    rw [schwIndexRadialDeriv, show M / r ^ 2 = 2 * t / r by unfold t; ring]
    change -(r * (-(2 * t / r) * (1 + t) ^ 2 * (2 - t) / (1 - t) ^ 2)) =
      2 * (t * (2 - t)) * ((1 + t) ^ 2 / (1 - t) ^ 2)
    field_simp
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [hv, one_lt_div hh]
    exact (show 1 - t < 1 by linarith).trans_le (one_le_pow₀ (by linarith))
  · rw [hd, schwarzGradient]
    have : 0 < 2 - t := by linarith
    positivity
  · rw [slope, ← sub_neg_eq_add, hd, hv]
    have he : ((1 + t) ^ 3 / (1 - t) - schwarzGradient t - 1) * (1 - t) ^ 2 =
        t ^ 2 * (t ^ 2 - 2 * t - 7) := by
      unfold schwarzGradient
      field_simp
      ring
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ (sq_pos_of_pos hh)
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)

theorem schw_strict {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (hw : 16 * M ≤ b)
    (P : Ray (schw_model hM.le hb hw).outer) :
    (∫ x, straightDensity (schwIndexRadialDeriv M) b x) < ∫ s, P.rate s := by
  rw [P.rotation_integral.2]
  apply Model.strict_path
  · exact fun r hr => (schwarz_facts hM (show M < r by linarith)).1
  · exact fun r hr => (schwarz_facts hM (show M < r by linarith)).2.1
  · exact fun r hr => (schwarz_facts hM (show M < r by linarith)).2.2.1
  · intro r R hr hR
    have hr' : M < r := by linarith
    have hp := hM.trans hr'
    have hR' := hp.trans hR
    rw [(schwarz_facts hM (hr'.trans hR)).2.2.2, (schwarz_facts hM hr').2.2.2]
    exact schwarz_strict (by positivity)
      (div_lt_div_of_pos_left hM (by positivity) (by linarith))
      ((div_lt_one (by positivity)).mpr (by linarith))

end SeedCore.V5.B5Bend
end

import SeedCore.V5.Fock.B6Peak

/-! Uniform approximation of arbitrary continuous functions on S³. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin


def approx (n : ℕ) (f : S → ℂ) (u : S) :=
  (mass n)⁻¹ • (∫ v, (peak u v ^ n) • f v ∂surface)

theorem approx_error {f : S → ℂ} (hf : Continuous f) {C ε δ : ℝ} (hc : 0 ≤ C)
    (hb : ∀ u, ‖f u‖ ≤ C) (hε : 0 ≤ ε) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hm : ∀ x y, dist x y < δ → dist (f x) (f y) < ε) (n : ℕ) (u : S) :
    dist (approx n f u) (f u) ≤
      ε + 2*C*area*((1-δ^2/4)^n / mass n) := by
  let a := 1-δ^2/4
  have ha : 0 ≤ a := by unfold a; nlinarith
  let F (v : S) := (peak u v ^ n) • (f v - f u)
  have he : approx n f u - f u = (mass n)⁻¹ • ∫ v, F v ∂surface := by
    have hi : Integrable (fun v => peak u v ^ n • f v) surface :=
      (((peak_cont u).pow n).smul hf).integrable_of_hasCompactSupport
      (μ := surface) (HasCompactSupport.of_compactSpace _)
    unfold F
    simp_rw [smul_sub]
    rw [integral_sub hi ((peak_int u n).smul_const (f u)),integral_smul_const,
      mass_at,smul_sub,inv_smul_smul₀ (mass_pos n).ne']
    rfl
  have hpt (v : S) : ‖F v‖ ≤ ε * peak u v ^ n + 2*C*a^n := by
    have hp := pow_nonneg (peak_nn u v) n
    unfold F
    rw [norm_smul,Real.norm_of_nonneg hp,← dist_eq_norm,dist_comm]
    by_cases h : dist u v < δ
    · exact le_add_of_le_of_nonneg
        ((mul_le_mul_of_nonneg_left (hm u v h).le hp).trans_eq (mul_comm _ _))
        (by positivity)
    have h1 : dist (f u) (f v) ≤ 2*C := by
      rw [dist_eq_norm]
      linarith [norm_sub_le (f u) (f v),hb u,hb v]
    have h2 : peak u v ≤ a := by unfold peak a; nlinarith [not_lt.mp h]
    rw [mul_comm _ (dist _ _)]
    exact le_add_of_nonneg_of_le (mul_nonneg hε hp)
      (mul_le_mul h1 (pow_le_pow_left₀ (peak_nn u v) h2 n) hp (by positivity))
  have hi : Integrable F surface :=
    ((((peak_cont u).pow n).smul (hf.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg := (peak_int u n).const_mul ε
  have hi' : Integrable (fun v => ε * peak u v ^ n + 2*C*a^n) surface :=
    hg.add (integrable_const _)
  have hx := (norm_integral_le_integral_norm F).trans (integral_mono hi.norm hi' hpt)
  rw [integral_add hg (integrable_const _),integral_const_mul,mass_at,
    integral_const, surface_area, smul_eq_mul] at hx
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mass_pos n).le)]
  refine (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (mass_pos n).le)).trans_eq ?_
  unfold area a
  field_simp [(mass_pos n).ne']

theorem approx_uniform {f : S → ℂ} (hf : Continuous f) : TendstoUniformly
    (fun n => approx n f) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hb (u : S) := hC u (mem_univ _)
  have hc := (norm_nonneg _).trans (hb base)
  obtain ⟨d,hd,hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) _ (half_pos hε)
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd one_pos
  have hd' : δ ≤ 1 := min_le_right _ _
  have ht := (mass_tail (a := 1-δ^2/4) (by nlinarith)
    (by nlinarith [sq_pos_of_pos hδ])).const_mul (2*C*area)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  intro u
  rw [dist_comm]
  have hi := approx_error hf hc hb (half_pos hε).le hδ hd'
    (fun _ _ h => hm (lt_of_lt_of_le h (min_le_left _ _))) n u
  exact hi.trans_lt (by linarith)

end SeedCore.V5.B6Sphere

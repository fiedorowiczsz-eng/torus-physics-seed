import SeedCore.V5.Optics.B5BendHierarchy
import SeedCore.V5.Optics.B5BendSimpleOrbit

/-!
# Strict comparison with the full straight-line quadrature

The comparison at equal optical radius survives in the strong field.
For the PPN family with -1 < γ ≤ 3 and for the isotropic Schwarzschild
index we show the strict three-way ordering at every exterior scattering
impact. For larger γ the curved versus full straight comparison is also
proved throughout the uniform remainder interval.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_BargmannCounterexampleAndOpticsLink
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

private theorem scaled_line {b : ℝ} (hb : 0 < b) (dn : ℝ → ℝ) (q : ℝ) :
    b * straightDensity dn b (b * q) = Model.lineKernel dn b q := by
  have h : √((b * q) ^ 2 + b ^ 2) = b * scale q := by
    rw [show (b * q) ^ 2 + b ^ 2 = b ^ 2 * (1 + q ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
    rfl
  unfold straightDensity Model.lineKernel
  rw [h, weight_eq]
  field_simp [hb.ne', (scale_pos q).ne']

theorem strict_full (hi : ∀ r, E.cut < r → 1 < n r)
    (hg : ∀ r, E.cut < r → 0 < -(r * dn r))
    (hf : ∀ r, E.cut < r → -(opticalRadius n r * dn (opticalRadius n r)) <
      -(r * dn r) / slope n dn r) :
    Integrable (straightDensity dn b) ∧ (∫ x, straightDensity dn b x) < E.angle := by
  have hscale : Continuous scale :=
    continuous_iff_continuousAt.mpr fun q => (scale_deriv q).continuousAt
  have hl (q : ℝ) : E.cut < b * scale q := by
    rw [← E.radial_eq]
    exact (E.radius_gt q).trans (lt_mul_of_one_lt_right (E.radius_pos q) (hi _ (E.radius_gt q)))
  have hc : Continuous (fun q => dn (b * scale q)) :=
    continuous_iff_continuousAt.mpr fun q =>
      (E.cont.continuousAt (Ici_mem_nhds (hl q))).comp (f := fun u => b * scale u)
        (hscale.const_mul b).continuousAt
  have hmeas : AEStronglyMeasurable (Model.lineKernel dn b) volume :=
    weight_int.aestronglyMeasurable.mul ((hscale.const_mul b).mul hc).neg.aestronglyMeasurable
  have hlt (q : ℝ) : Model.lineKernel dn b q < E.kernel q := by
    rw [Model.lineKernel, ← E.radial_eq]
    exact mul_lt_mul_of_pos_left (hf _ (E.radius_gt q)) (weight_pos q)
  have hlint : Integrable (Model.lineKernel dn b) := by
    refine E.kernel_integrable.mono' hmeas (Eventually.of_forall fun q => ?_)
    have hp : 0 < Model.lineKernel dn b q := mul_pos (weight_pos _) (hg _ (hl q))
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact (hlt q).le
  constructor
  · rw [← integrable_comp_mul_left_iff _ E.hb.ne']
    refine (hlint.const_mul b⁻¹).congr (Eventually.of_forall fun q => ?_)
    change b⁻¹ * Model.lineKernel dn b q = straightDensity dn b (b * q)
    rw [← scaled_line E.hb, inv_mul_cancel_left₀ E.hb.ne']
  · have he := strict_integral hlint E.kernel_integrable hlt
    rw [show Model.lineKernel dn b = fun q => b * straightDensity dn b (b * q) from
        funext fun q => (scaled_line E.hb dn q).symm, integral_const_mul,
      Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.mpr E.hb),
      mul_inv_cancel_left₀ E.hb.ne'] at he
    exact he

theorem strict_born {γ M : ℝ} (hi : ∀ r, E.cut < r → 1 < n r)
    (hg : ∀ r, E.cut < r → (1 + γ) * M / r < -(r * dn r))
    (hf : Integrable (straightDensity dn b)) :
    (∫ x, deflectionIntegrand γ M b x) < ∫ x, straightDensity dn b x := by
  apply strict_integral (deflectionIntegrand_integrable γ M E.hb) hf
  intro x
  let R := √(x ^ 2 + b ^ 2)
  have hb : b ≤ R := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  have hr := E.hb.trans_le hb
  have hc : E.cut < R := by
    have hh : E.radius 0 < b :=
      (lt_mul_of_one_lt_right (E.radius_pos 0) (hi _ (E.radius_gt 0))).trans_eq E.turn_eq
    exact ((E.radius_gt 0).trans hh).trans_le hb
  have hh := hg R hc
  change (1 + γ) * M * b / R ^ 3 < -b * dn R / R
  rw [div_lt_iff₀ hr] at hh
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hh E.hb]

end Outer

namespace PPN.Family

variable {γ M r b : ℝ}

theorem balance (hγ : -1 < γ) (hM : 0 < M) (hr : 2 * M < r) :
    (index γ M r ^ 2 - 1) * (r - 2 * M) = 2 * (1 + γ) * M := by
  rw [index_sq hγ.le hM hr, sub_mul, div_mul_cancel₀ _ (sub_pos.mpr hr).ne']
  ring

theorem index_gt (hγ : -1 < γ) (hM : 0 < M) (hr : 2 * M < r) : 1 < index γ M r := by
  have ha : 0 < 1 + γ := by linarith
  have hv : 0 < index γ M r ^ 2 - 1 :=
    pos_of_mul_pos_left ((balance hγ hM hr).trans_gt (by positivity)) (sub_nonneg.mpr hr.le)
  nlinarith [index_ge hγ.le hM hr]

theorem force_eq (hM : 0 < M) (hr : 2 * M < r) (γ : ℝ) :
    -(r * gradient γ M r) = (1 + γ) * M * r / ((r - 2 * M) ^ 2 * index γ M r) := by
  rw [gradient_eq hM hr]
  ring

theorem force_pos (hγ : -1 < γ) (hM : 0 < M) (hr : 2 * M < r) :
    0 < -(r * gradient γ M r) := by
  have ha : 0 < 1 + γ := by linarith
  have hi := zero_lt_one.trans (index_gt hγ hM hr)
  have hp := (mul_pos two_pos hM).trans hr
  have hd := sub_pos.mpr hr
  rw [force_eq hM hr]
  positivity

theorem force_identity (hγ : -1 < γ) (hM : 0 < M) (hr : 2 * M < r) :
    2 * (r - 2 * M) * index γ M r * (-(r * gradient γ M r)) = r * (index γ M r ^ 2 - 1) := by
  have hi := zero_lt_one.trans (index_gt hγ hM hr)
  have hd := sub_pos.mpr hr
  rw [force_eq hM hr]
  field_simp
  linear_combination -r * balance hγ hM hr

theorem slope_le_one (hγ : -1 < γ) (hγ' : γ ≤ 3) (hM : 0 < M) (hr : 2 * M < r) :
    slope (index γ M) (gradient γ M) r ≤ 1 := by
  let v := index γ M r
  have hv : 1 < v := index_gt hγ hM hr
  have hb : (v ^ 2 - 1) * (r - 2 * M) = 2 * (1 + γ) * M := balance hγ hM hr
  have hx : r * (v - 1) ≤ 4 * M * v := by
    apply le_of_mul_le_mul_right _ (show 0 < v + 1 by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr hγ') hM.le,
      mul_nonneg (show 0 ≤ (v + 1) ^ 2 - 4 by nlinarith) hM.le]
  have hg : 2 * (r - 2 * M) * v * (-(r * gradient γ M r)) = r * (v ^ 2 - 1) :=
    force_identity hγ hM hr
  change v + r * gradient γ M r ≤ 1
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos two_pos (sub_pos.mpr hr)) (zero_lt_one.trans hv))
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv.le)]

theorem slope_le_far (hγ : -1 < γ) (hM : 0 < M) (hr : 4 * M ≤ r)
    (hu : index γ M r ≤ 2) :
    slope (index γ M) (gradient γ M) r ≤ index γ M (opticalRadius (index γ M) r) := by
  let v := index γ M r
  let R := opticalRadius (index γ M) r
  let V := index γ M R
  let D := slope (index γ M) (gradient γ M) r
  have hp : 2 * M < r := by linarith
  have h₀ : 0 < r := by linarith
  have hv : 1 < v := index_gt hγ hM hp
  have hR : r < R := lt_mul_of_one_lt_right h₀ hv
  have hV : 1 < V := index_gt hγ hM (hp.trans hR)
  have hb : (v ^ 2 - 1) * (r - 2 * M) = 2 * (1 + γ) * M := balance hγ hM hp
  have hb' : (V ^ 2 - 1) * (R - 2 * M) = 2 * (1 + γ) * M := balance hγ hM (hp.trans hR)
  have ht : R - 2 * M ≤ 4 * (r - 2 * M) := by
    change r * index γ M r - 2 * M ≤ _
    linarith [mul_le_mul_of_nonneg_left hu h₀.le]
  have hh : v ^ 2 - 1 ≤ 4 * (V ^ 2 - 1) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hp)
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ V ^ 2 - 1 by nlinarith)]
  have hg : 2 * (r - 2 * M) * v * (-(r * gradient γ M r)) = r * (v ^ 2 - 1) :=
    force_identity hγ hM hp
  have hD : 2 * v * D ≤ v ^ 2 + 1 := by
    change 2 * v * (v + r * gradient γ M r) ≤ _
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    linarith [mul_nonneg hM.le (show 0 ≤ v ^ 2 - 1 by nlinarith)]
  have he : (v ^ 2 + 1) ^ 2 ≤ (2 * v * V) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg v)]
  have hv₀ := mul_pos two_pos (zero_lt_one.trans hv)
  exact le_of_mul_le_mul_left (hD.trans ((sq_le_sq₀ (by positivity)
    (mul_pos hv₀ (zero_lt_one.trans hV)).le).mp he)) hv₀

theorem force_vs_born (hγ : -1 < γ) (hγ' : γ ≤ 3) (hM : 0 < M) (hr : 2 * M < r) :
    (1 + γ) * M / r < -(r * gradient γ M r) := by
  have ha : 0 < 1 + γ := by linarith
  have hd := sub_pos.mpr hr
  have hi := zero_lt_one.trans (index_gt hγ hM hr)
  have hp := (mul_pos two_pos hM).trans hr
  have h : ((r - 2 * M) ^ 2 * index γ M r) ^ 2 < (r ^ 2) ^ 2 := by
    rw [mul_pow, index_sq hγ.le hM hr, ← pow_mul, ← pow_mul]
    have he : (r - 2 * M) ^ (2 * 2) * ((r + 2 * γ * M) / (r - 2 * M)) =
        (r - 2 * M) ^ 3 * (r + 2 * γ * M) := by norm_num; field_simp
    rw [he]
    have hh : r + 2 * γ * M ≤ r + 6 * M := by linarith [mul_le_mul_of_nonneg_right hγ' hM.le]
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hd.le _)).trans_lt ?_
    rw [show r ^ (2 * 2) = (r - 2 * M) ^ 3 * (r + 6 * M) +
      (24 * (r - 2 * M) ^ 2 * M ^ 2 + 32 * (r - 2 * M) * M ^ 3 + 16 * M ^ 4) by ring]
    exact lt_add_of_pos_right _ (by positivity)
  have hh := (sq_lt_sq₀ (by positivity) (sq_nonneg _)).mp h
  rw [force_eq hM hr, div_lt_div_iff₀ hp (by positivity)]
  linarith [mul_lt_mul_of_pos_left hh (mul_pos ha hM)]

theorem full_lt_curved (hγ : -1 < γ) (hM : 0 < M) (hr : 2 * M < r)
    (hs : 0 < slope (index γ M) (gradient γ M) r)
    (hl : slope (index γ M) (gradient γ M) r ≤ index γ M (opticalRadius (index γ M) r)) :
    -(opticalRadius (index γ M) r * gradient γ M (opticalRadius (index γ M) r)) <
      -(r * gradient γ M r) / slope (index γ M) (gradient γ M) r := by
  let v := index γ M r
  let R := opticalRadius (index γ M) r
  let D := slope (index γ M) (gradient γ M) r
  have hp : 0 < r := by linarith
  have hv : 1 < v := index_gt hγ hM hr
  have hR : r < R := lt_mul_of_one_lt_right hp hv
  have hd : 0 < (r - 2 * M) * v :=
    mul_pos (sub_pos.mpr hr) (zero_lt_one.trans hv)
  have hh : (r - 2 * M) * v < R - 2 * M := by
    change (r - 2 * M) * v < r * v - 2 * M
    nlinarith
  have hl' : ((r - 2 * M) * v) ^ 2 * D < (R - 2 * M) ^ 2 * index γ M R :=
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hh hd.le (by decide : 2 ≠ 0)) hs).trans_le
      (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  have ha : 0 < 1 + γ := by linarith
  have hi : 0 < v := zero_lt_one.trans hv
  have h₀ : 0 < D := hs
  have h₁ := sub_pos.mpr hr
  rw [force_eq hM (hr.trans hR), force_eq hM hr]
  refine (div_lt_div_of_pos_left (mul_pos (mul_pos ha hM) (hp.trans hR))
    (mul_pos (sq_pos_of_pos hd) hs) hl').trans_eq ?_
  change (1 + γ) * M * (r * v) / (((r - 2 * M) * v) ^ 2 * D) =
    (1 + γ) * M * r / ((r - 2 * M) ^ 2 * v) / D
  field_simp

theorem strict_full (hγ : -1 < γ) (hM : 0 < M)
    (E : Outer (index γ M) (gradient γ M) b) (hc : 2 * M ≤ E.cut)
    (h : γ ≤ 3 ∨ (4 * M ≤ E.cut ∧ E.hi ≤ 2)) :
    Integrable (deflectionFullIntegrand γ M b) ∧ (∫ x, deflectionFullIntegrand γ M b x) < E.angle := by
  rw [← full_density_eq]
  refine E.strict_full (fun _ hr => index_gt hγ hM (hc.trans_lt hr))
    (fun _ hr => force_pos hγ hM (hc.trans_lt hr)) ?_
  intro r hr
  have hp := hc.trans_lt hr
  apply full_lt_curved hγ hM hp (E.slope_pos hr.le)
  rcases h with h | ⟨hl, hu⟩
  · have hh : r < opticalRadius (index γ M) r :=
      lt_mul_of_one_lt_right (E.hcut.trans hr) (index_gt hγ hM hp)
    exact (slope_le_one hγ h hM hp).trans (index_ge hγ.le hM (hp.trans hh))
  · exact slope_le_far hγ hM (hl.trans hr.le) ((E.indexBounds r hr.le).2.trans hu)

theorem global_comparison (hγ : -1 < γ) (hγ' : γ ≤ 3) (hM : 0 < M) (hb : 0 < b)
    (P : Escape (index γ M) (gradient γ M) (2 * M) b) :
    Integrable (deflectionFullIntegrand γ M b) ∧ Integrable P.rate ∧
    (∫ x, deflectionIntegrand γ M b x) < (∫ x, deflectionFullIntegrand γ M b x) ∧
    (∫ x, deflectionFullIntegrand γ M b x) < ∫ s, P.rate s := by
  have ht := (scattering_iff hγ.le hM hb).mp ⟨P⟩
  obtain ⟨E, h⟩ := supercritical hγ.le hM hb ht
  have hc := (photon_gt hγ hM).trans h
  obtain ⟨hi, hh⟩ := strict_full hγ hM E hc.le (Or.inl hγ')
  have hp := (P.toRay E).rotation_integral
  refine ⟨hi, hp.1, ?_, hh.trans_eq hp.2.symm⟩
  rw [← full_density_eq] at hi ⊢
  exact E.strict_born (fun _ hr => index_gt hγ hM (hc.trans hr))
    (fun _ hr => force_vs_born hγ hγ' hM (hc.trans hr)) hi

end PPN.Family

theorem ppn_strict {γ M b : ℝ} (hγ : -1 < γ) (hM : 0 < M) (hb : 0 < b)
    (hw : 8 * (paramScale γ * M) ≤ b) (P : Ray (ppn_model hγ.le hM.le hb hw).outer) :
    (∫ x, deflectionFullIntegrand γ M b x) < ∫ s, P.rate s := by
  have h₂ : 2 ≤ paramScale γ := le_max_left _ _
  have hcut : 4 * M ≤ b / 2 := by linarith [mul_le_mul_of_nonneg_right h₂ hM.le]
  rw [P.rotation_integral.2]
  exact (PPN.Family.strict_full hγ hM (ppn_model hγ.le hM.le hb hw).outer (show 2 * M ≤ b / 2 by linarith)
    (Or.inr ⟨hcut, le_rfl⟩)).2

namespace Schwarzschild

variable {M b r : ℝ}

/-- Ratio of the force to M/r, viewed as a function of t=M/(2r). -/
def amplification (t : ℝ) : ℝ := (2 + 3 * t - t ^ 3) / (1 - t) ^ 2

theorem amplification_strict {u t : ℝ} (hu : 0 ≤ u) (h : u < t) (ht : t < 1) :
    amplification u < amplification t := by
  have ht' := hu.trans_lt h
  have hp : u ^ 2 < 1 := by nlinarith
  have h₁ : 2 + 3 * u - u ^ 3 < 2 + 3 * t - t ^ 3 := by
    have hh : 0 < 3 - (t ^ 2 + t * u + u ^ 2) := by nlinarith
    nlinarith [mul_pos (sub_pos.mpr h) hh]
  have h₂ : 0 < 2 + 3 * u - u ^ 3 := by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hp.le)]
  exact (div_lt_div_of_pos_right h₁ (sq_pos_of_pos (by linarith : 0 < 1 - u))).trans_le
    (div_le_div_of_nonneg_left (h₂.trans h₁).le (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) (by linarith) 2))

theorem amplitude_form (hM : 0 < M) (hr : M < r) :
    -(r * schwIndexRadialDeriv M r) = M / r * amplification (M / (2 * r)) := by
  have hp := hM.trans hr
  have hd : 0 < 1 - M / (2 * r) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [schwIndexRadialDeriv, amplification]
  field_simp
  ring

theorem force_vs_born (hM : 0 < M) (hr : M < r) :
    (1 + 1) * M / r < -(r * schwIndexRadialDeriv M r) := by
  have hp := hM.trans hr
  have ht : M / (2 * r) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he := amplification_strict le_rfl (by positivity : 0 < M / (2 * r)) ht
  rw [show amplification 0 = 2 by norm_num [amplification]] at he
  rw [amplitude_form hM hr, show (1 + 1) * M / r = M / r * 2 by ring]
  exact mul_lt_mul_of_pos_left he (div_pos hM hp)

theorem slope_le_one (hM : 0 < M) (hr : M < r) :
    slope (schwIndex M) (schwIndexRadialDeriv M) r ≤ 1 := by
  let t := M / (2 * r)
  have hp := hM.trans hr
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 := (div_lt_one (by positivity : 0 < 2 * r)).mpr (by linarith)
  have hh := sub_pos.mpr hu
  rw [slope, ← sub_neg_eq_add, amplitude_form hM hr, schwIndex_explicit,
    show M / r = 2 * t by unfold t; ring]
  change (1 + t) ^ 3 / (1 - t) - 2 * t * amplification t ≤ 1
  unfold amplification
  field_simp
  linarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 7 + 2 * t - t ^ 2 by nlinarith)]

theorem global_comparison (hM : 0 < M) (hb : 0 < b)
    (P : Escape (schwIndex M) (schwIndexRadialDeriv M) (M / 2) b) :
    Integrable (straightDensity (schwIndexRadialDeriv M) b) ∧ Integrable P.rate ∧
    (∫ x, deflectionIntegrand 1 M b x) < (∫ x, straightDensity (schwIndexRadialDeriv M) b x) ∧
    (∫ x, straightDensity (schwIndexRadialDeriv M) b x) < ∫ s, P.rate s := by
  have ht := (scattering_iff hM hb).mp ⟨P⟩
  obtain ⟨E, h⟩ := supercritical hM hb ht
  have hc := (photon_gt hM).trans h
  have hi (r : ℝ) (hr : E.cut < r) : 1 < schwIndex M r := by
    refine lt_trans ?_ (Hierarchy.schw_index_gt hM ((half_lt_self hM).trans (hc.trans hr)))
    have hp := hM.trans (hc.trans hr)
    rw [weakOpticalIndex]
    exact lt_add_of_pos_right _ (by positivity)
  have hg (r : ℝ) (hr : E.cut < r) : 0 < -(r * schwIndexRadialDeriv M r) := by
    have hp := hM.trans (hc.trans hr)
    exact lt_trans (by positivity) (force_vs_born hM (hc.trans hr))
  have hf (r : ℝ) (hr : E.cut < r) :
      -(opticalRadius (schwIndex M) r * schwIndexRadialDeriv M (opticalRadius (schwIndex M) r)) <
      -(r * schwIndexRadialDeriv M r) / slope (schwIndex M) (schwIndexRadialDeriv M) r := by
    let R := opticalRadius (schwIndex M) r
    have h₀ := hc.trans hr
    have hr' := hM.trans h₀
    have hR : r < R := lt_mul_of_one_lt_right hr' (hi r hr)
    have hR' := hr'.trans hR
    have h₁ := div_lt_div_of_pos_left hM hr' hR
    have h₂ := amplification_strict (by positivity : 0 ≤ M / (2 * R))
      (div_lt_div_of_pos_left hM (by positivity) (by linarith : 2 * r < 2 * R))
      ((div_lt_one (by positivity)).mpr (by linarith))
    have ha := amplification_strict le_rfl (by positivity : 0 < M / (2 * R))
      ((div_lt_one (by positivity)).mpr (by linarith))
    have ha' : 0 < amplification (M / (2 * R)) :=
      (show 0 < amplification 0 by norm_num [amplification]).trans ha
    refine lt_of_lt_of_le ?_ ((le_div_iff₀ (E.slope_pos hr.le)).mpr
      (mul_le_of_le_one_right (hg _ hr).le (slope_le_one hM h₀)))
    rw [amplitude_form hM (h₀.trans hR), amplitude_form hM h₀]
    exact (mul_lt_mul_of_pos_right h₁ ha').trans (mul_lt_mul_of_pos_left h₂ (div_pos hM hr'))
  obtain ⟨hI, he⟩ := E.strict_full hi hg hf
  have hp := (P.toRay E).rotation_integral
  exact ⟨hI, hp.1, E.strict_born hi (fun _ hr => force_vs_born hM (hc.trans hr)) hI,
    he.trans_eq hp.2.symm⟩

end Schwarzschild
end SeedCore.V5.B5Bend

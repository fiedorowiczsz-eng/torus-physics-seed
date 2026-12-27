import SeedCore.V5.Optics.B5BendJet
import SeedCore.L5_UnifiedEYMHPlebanski

set_option autoImplicit false

/-!
# Comparing straight-line and exact bending at the same impact parameter

For a normalized scale m the leading contribution is 2 a m/b. The second
coefficient is π c/2 in the straight-line integral of the full gradient and
π (a²+c)/2 on the ray. The bounds below also control the difference itself.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology

/-- Minus the transverse derivative of the full index on y=b. -/
def straightDensity (dn : ℝ → ℝ) (b x : ℝ) : ℝ :=
  let r := √(x ^ 2 + b ^ 2)
  (-b) * dn r / r

def straightAngle (dn : ℝ → ℝ) (b : ℝ) : ℝ := ∫ x, straightDensity dn b x

/-- Exterior data for a second order comparison. Instantiated from explicit
index formulas, with no assumptions about a ray, a quadrature or a limit. -/
structure Model (n dn : ℝ → ℝ) (b m a c : ℝ) : Prop where
  hb : 0 < b
  hm : 0 ≤ m
  weak : 8 * m ≤ b
  deriv : ∀ r, b / 2 ≤ r → HasDerivAt n (dn r) r
  cont : ContinuousOn dn (Ici (b / 2))
  jet : ∀ r, b / 2 ≤ r → Jet a c (m / r) (n r) (-(r * dn r))

namespace Model

variable {n dn : ℝ → ℝ} {b m a c : ℝ} (H : Model n dn b m a c)

def outer : Outer n dn b where
  cut := b / 2
  lo := 1 / 2
  hi := 2
  hb := H.hb
  hcut := half_pos H.hb
  hlo := by norm_num
  deriv := H.deriv
  cont := H.cont
  indexBounds := by
    intro r hr
    have j := H.jet r hr
    constructor <;> linarith [j.bottom, j.top, j.small]
  slopeBounds := by
    intro r hr
    simpa only [slope, sub_neg_eq_add] using (H.jet r hr).denom
  edge := by
    have j := H.jet (b / 2) le_rfl
    have h : n (b / 2) < 2 := by linarith [j.top, j.small]
    unfold opticalRadius
    linarith [mul_lt_mul_of_pos_left h H.hb]

include H

theorem normalized : Tendsto n atTop (𝓝 1) := by
  have ht : Tendsto (fun r : ℝ => m / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hi : Tendsto (fun r : ℝ => 1 + 4 / 3 * (m / r)) atTop (𝓝 1) := by
    simpa using (ht.const_mul (4 / 3 : ℝ)).const_add 1
  refine tendsto_const_nhds.squeeze' hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (b / 2)] with r hr using (H.jet r hr).bottom
  · filter_upwards [eventually_ge_atTop (b / 2)] with r hr using (H.jet r hr).top

theorem exact_local (q : ℝ) :
    |H.outer.kernel q - profile a (a ^ 2 + c) (m / b) q| ≤
      weight q * (128 * (m / b / scale q) ^ 3) := by
  let r := H.outer.radius q
  have hr : b / 2 ≤ r := (H.outer.radius_gt q).le
  have hR : r * n r = b * scale q := H.outer.radial_eq q
  have he : m / r = m / b / scale q * n r := by
    have hp : 0 < r := H.outer.radius_pos _
    field_simp [H.hb.ne', (scale_pos q).ne']
    linear_combination -m * hR
  have hu := div_nonneg (div_nonneg H.hm H.hb.le) (scale_pos q).le
  have h := (H.jet _ hr).bent hu he
  rw [sub_neg_eq_add] at h
  rw [Outer.kernel, profile_eq, ← mul_sub, abs_mul, abs_of_pos (weight_pos q)]
  exact mul_le_mul_of_nonneg_left h (weight_pos q).le

theorem exact_estimate :
    |H.outer.angle - expansion a (a ^ 2 + c) (m / b)| ≤ π / 2 * 128 * (m / b) ^ 3 :=
  integrated_error H.outer.kernel_integrable (div_nonneg H.hm H.hb.le)
    (by norm_num) H.exact_local

theorem born_estimate :
    |H.outer.angle - 2 * a * (m / b)| ≤ 9 * π * (m / b) ^ 2 := by
  have j := H.jet (b / 2) le_rfl
  have ha := sq_le_sq.mpr (j.ha.trans (le_abs_self 1))
  have hc := abs_le.mp j.hc
  have he : m / b ≤ 1 / 8 := (div_le_iff₀ H.hb).mpr (by linarith [H.weak])
  have hp := mul_nonneg Real.pi_pos.le (sq_nonneg (m / b))
  have h₁ := mul_le_mul_of_nonneg_left he hp
  have h₂ := mul_le_mul_of_nonneg_left (show a ^ 2 + c ≤ 2 by linarith [hc.2]) hp
  have h₃ := mul_le_mul_of_nonneg_left (show -2 ≤ a ^ 2 + c by linarith [hc.1, sq_nonneg a]) hp
  have h := abs_le.mp H.exact_estimate
  unfold expansion at h
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem straight_gradient (x : ℝ) :
    HasDerivAt (fun y => -n (√(x ^ 2 + y ^ 2))) (straightDensity dn b x) b := by
  have he : b ≤ √(x ^ 2 + b ^ 2) := by
    simpa only [Real.sqrt_sq H.hb.le] using
      Real.sqrt_le_sqrt (show b ^ 2 ≤ x ^ 2 + b ^ 2 by nlinarith [sq_nonneg x])
  have hr := ((hasDerivAt_pow 2 b).const_add (x ^ 2)).sqrt (by have := H.hb; positivity)
  have hn := H.deriv _ ((half_le_self H.hb.le).trans he)
  refine (hn.comp b hr).neg.congr_deriv ?_
  unfold straightDensity
  norm_num
  ring

omit H in
def lineKernel (dn : ℝ → ℝ) (b q : ℝ) : ℝ :=
  weight q * (-(b * scale q * dn (b * scale q)))

theorem line_eq (q : ℝ) :
    b * straightDensity dn b (b * q) = lineKernel dn b q := by
  have h : √((b * q) ^ 2 + b ^ 2) = b * scale q := by
    rw [show (b * q) ^ 2 + b ^ 2 = b ^ 2 * (1 + q ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq H.hb.le]
    rfl
  unfold straightDensity lineKernel
  rw [h, weight_eq]
  field_simp [H.hb.ne', (scale_pos q).ne']

theorem line_integrable : Integrable (lineKernel dn b) := by
  have hscale : Continuous scale :=
    continuous_iff_continuousAt.mpr fun q => (scale_deriv q).continuousAt
  have hl (q : ℝ) : b / 2 < b * scale q :=
    lt_of_lt_of_le (half_lt_self H.hb) (le_mul_of_one_le_right H.hb.le (one_le_scale q))
  have hc : Continuous (fun q => dn (b * scale q)) :=
    continuous_iff_continuousAt.mpr fun q =>
      (H.cont.continuousAt (Ici_mem_nhds (hl q))).comp (f := fun u => b * scale u)
        (hscale.const_mul b).continuousAt
  have hmeas : AEStronglyMeasurable (lineKernel dn b) volume :=
    weight_int.aestronglyMeasurable.mul ((hscale.const_mul b).mul hc).neg.aestronglyMeasurable
  refine weight_int.mono' hmeas (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, lineKernel, abs_mul, abs_of_pos (weight_pos q)]
  have j := H.jet _ (hl q).le
  exact mul_le_of_le_one_right (weight_pos q).le (by linarith [j.grad, j.small])

theorem straight_integrable : Integrable (straightDensity dn b) := by
  rw [← integrable_comp_mul_left_iff _ H.hb.ne']
  refine (H.line_integrable.const_mul b⁻¹).congr (Eventually.of_forall fun q => ?_)
  change b⁻¹ * lineKernel dn b q = straightDensity dn b (b * q)
  rw [← H.line_eq, inv_mul_cancel_left₀ H.hb.ne']

theorem straight_eq : straightAngle dn b = ∫ q, lineKernel dn b q := by
  have h : lineKernel dn b = fun q => b * straightDensity dn b (b * q) :=
    funext fun q => (H.line_eq q).symm
  rw [straightAngle, h, integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr H.hb), mul_inv_cancel_left₀ H.hb.ne']

theorem straight_estimate :
    |straightAngle dn b - expansion a c (m / b)| ≤ π / 2 * 20 * (m / b) ^ 3 := by
  rw [H.straight_eq]
  apply integrated_error H.line_integrable (div_nonneg H.hm H.hb.le) (by norm_num)
  intro q
  have h := (H.jet _ ((half_le_self H.hb.le).trans
    (le_mul_of_one_le_right H.hb.le (one_le_scale q)))).grad_quad
  rw [← div_div] at h
  rw [lineKernel, profile_eq, ← mul_sub, abs_mul, abs_of_pos (weight_pos q)]
  exact mul_le_mul_of_nonneg_left h (weight_pos q).le

theorem path_correction :
    |(H.outer.angle - straightAngle dn b) - π / 2 * a ^ 2 * (m / b) ^ 2| ≤
      π / 2 * 148 * (m / b) ^ 3 := by
  have hb := abs_le.mp H.exact_estimate
  have hs := abs_le.mp H.straight_estimate
  unfold expansion at hb hs
  exact abs_le.mpr ⟨by linarith [hb.1, hs.2], by linarith [hb.2, hs.1]⟩

end Model
end SeedCore.V5.B5Bend
end

/-!
# SEED normalizations

The PPN square root and the exact isotropic Schwarzschild index are distinct
models. Their first jets agree for γ=1, while their second jets differ.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_UnifiedEYMHPlebanski

def paramScale (γ : ℝ) : ℝ := max 2 (1 + γ)
def ppnA (γ : ℝ) : ℝ := (1 + γ) / paramScale γ
def ppnH (γ : ℝ) : ℝ := 2 / paramScale γ
def ppnC (γ : ℝ) : ℝ := ppnA γ * (2 * ppnH γ - ppnA γ)

theorem param_pos (γ : ℝ) : 0 < paramScale γ :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)

theorem ppnA_mem {γ : ℝ} (hγ : -1 ≤ γ) : ppnA γ ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith) (param_pos γ).le, (div_le_one (param_pos γ)).mpr (le_max_right _ _)⟩

theorem ppnH_mem (γ : ℝ) : ppnH γ ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by norm_num) (param_pos γ).le, (div_le_one (param_pos γ)).mpr (le_max_left _ _)⟩

theorem ppnA_eq (γ M r : ℝ) : ppnA γ * (paramScale γ * M / r) = (1 + γ) * M / r := by
  unfold ppnA
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (param_pos γ).ne']

theorem ppnH_eq (γ M r : ℝ) : ppnH γ * (paramScale γ * M / r) = 2 * M / r := by
  unfold ppnH
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (param_pos γ).ne']

theorem weak_region {b m r : ℝ} (hb : 0 < b) (hm : 0 ≤ m) (hw : 8 * m ≤ b)
    (hr : b / 2 ≤ r) : 0 < r ∧ 0 ≤ m / r ∧ m / r ≤ 1 / 4 := by
  have hp := lt_of_lt_of_le (half_pos hb) hr
  exact ⟨hp, div_nonneg hm hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

def weakGradient (γ M r : ℝ) : ℝ := -((1 + γ) * M) / r ^ 2

theorem weak_model {γ M b : ℝ} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hb : 0 < b)
    (hw : 8 * (paramScale γ * M) ≤ b) :
    Model (weakOpticalIndex γ M) (weakGradient γ M) b (paramScale γ * M) (ppnA γ) 0 := by
  have hm := mul_nonneg (param_pos γ).le hM
  refine ⟨hb, hm, hw, ?_, ?_, ?_⟩
  · intro r hr
    have hp := (weak_region hb hm hw hr).1
    have h := (hasDerivAt_const r ((1 + γ) * M)).div (hasDerivAt_id r) hp.ne'
    refine (h.const_add 1).congr_deriv ?_
    simp only [id_eq, weakGradient, zero_mul, mul_one, zero_sub]
  · intro r hr
    have hp := (weak_region hb hm hw hr).1
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hp.ne')).continuousWithinAt
  · intro r hr
    obtain ⟨hp, hz, hz'⟩ := weak_region hb hm hw hr
    have h := weak_jet (ppnA_mem hγ).1 (ppnA_mem hγ).2 hz hz'
    rw [ppnA_eq] at h
    have he : -(r * weakGradient γ M r) = (1 + γ) * M / r := by
      unfold weakGradient
      field_simp
    rw [he]
    exact h

theorem ppn_regular {γ M b r : ℝ} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hb : 0 < b)
    (hw : 8 * (paramScale γ * M) ≤ b) (hr : b / 2 ≤ r) :
    0 < r ∧ 0 < 1 - 2 * M / r ∧ 0 < 1 + 2 * γ * M / r ∧ 0 < opticalIndex γ (-M / r) := by
  obtain ⟨hp, hz, hz'⟩ := weak_region hb (mul_nonneg (param_pos γ).le hM) hw hr
  have h := mul_le_of_le_one_left hz (ppnH_mem γ).2
  rw [ppnH_eq] at h
  have hl : 0 < 1 - 2 * M / r := by linarith
  have ha := mul_nonneg (ppnA_mem hγ).1 hz
  rw [ppnA_eq] at ha
  have hu : 0 < 1 + 2 * γ * M / r := by
    rw [show 1 + 2 * γ * M / r = (1 - 2 * M / r) + 2 * ((1 + γ) * M / r) by ring]
    exact add_pos_of_pos_of_nonneg hl (mul_nonneg zero_le_two ha)
  refine ⟨hp, hl, hu, Real.sqrt_pos.mpr (div_pos ?_ ?_)⟩
  · rwa [show 1 - 2 * γ * (-M / r) = 1 + 2 * γ * M / r by ring]
  · rwa [show 1 + 2 * (-M / r) = 1 - 2 * M / r by ring]

theorem ppn_ratio {r H V : ℝ} (g M : ℝ) (hr : 0 < r) (hh : 0 < H) (hv : 0 < V) :
    -(r * (-g * M / (r ^ 2 * H ^ 2 * V))) * (H ^ 2 * V) = g * M / r := by
  field_simp

theorem ppn_model {γ M b : ℝ} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hb : 0 < b)
    (hw : 8 * (paramScale γ * M) ≤ b) :
    Model (fun r => opticalIndex γ (-M / r)) (opticalIndexRadialDeriv γ M) b
      (paramScale γ * M) (ppnA γ) (ppnC γ) := by
  have hm := mul_nonneg (param_pos γ).le hM
  refine ⟨hb, hm, hw, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hp, hl, hu, _⟩ := ppn_regular hγ hM hb hw hr
    exact opticalIndex_radial_hasDerivAt γ M hp hl hu
  · intro r hr
    obtain ⟨hp, hl, hu, hi⟩ := ppn_regular hγ hM hb hw hr
    have hn := (opticalIndex_radial_hasDerivAt γ M hp hl hu).continuousAt
    have hd : ContinuousAt (fun t => 1 - 2 * M / t) r :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hp.ne')
    have hden := ((continuousAt_id.pow 2).mul (hd.pow 2)).mul hn
    have hpos : 0 < r ^ 2 * (1 - 2 * M / r) ^ 2 * opticalIndex γ (-M / r) := by positivity
    exact (continuousAt_const.div hden hpos.ne').continuousWithinAt
  · intro r hr
    obtain ⟨hp, hl, hu, hi⟩ := ppn_regular hγ hM hb hw hr
    obtain ⟨_, hz, hz'⟩ := weak_region hb hm hw hr
    refine ppn_jet (ppnA_mem hγ).1 (ppnA_mem hγ).2 (ppnH_mem γ).1 (ppnH_mem γ).2
      hz hz' hi.le ?_ ?_
    · have hsq : opticalIndex γ (-M / r) ^ 2 = (1 + 2 * γ * M / r) / (1 - 2 * M / r) := by
        unfold opticalIndex
        rw [show 1 - 2 * γ * (-M / r) = 1 + 2 * γ * M / r by ring,
          show 1 + 2 * (-M / r) = 1 - 2 * M / r by ring, Real.sq_sqrt (div_pos hu hl).le]
      rw [hsq, ppnH_eq, mul_assoc 2 (ppnA γ), ppnA_eq, sub_mul, div_mul_cancel₀ _ hl.ne']
      ring
    · rw [ppnA_eq, ppnH_eq, opticalIndexRadialDeriv]
      exact ppn_ratio (1 + γ) M hp hl hi

theorem schw_model {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b) (hw : 16 * M ≤ b) :
    Model (schwIndex M) (schwIndexRadialDeriv M) b (2 * M) 1 (7 / 8) := by
  have hm : 0 ≤ 2 * M := by positivity
  have hweak : 8 * (2 * M) ≤ b := by linarith
  have reg (r : ℝ) (hr : b / 2 ≤ r) : 0 < r ∧ 0 < 1 - M / (2 * r) := by
    have hp := (weak_region hb hm hweak hr).1
    exact ⟨hp, sub_pos.mpr ((div_lt_one (by positivity : 0 < 2 * r)).mpr (by linarith))⟩
  refine ⟨hb, hm, hweak, ?_, ?_, ?_⟩
  · intro r hr
    exact schwIndex_radial_hasDerivAt M (reg r hr).1.ne' (reg r hr).2.ne'
  · intro r hr
    have hp := (reg r hr).1
    have hd : ContinuousAt (fun t => M / (2 * t)) r :=
      continuousAt_const.div (continuousAt_id.const_mul 2) (mul_pos two_pos hp).ne'
    have h₁ : ContinuousAt (fun t => -(M / t ^ 2)) r :=
      (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hp.ne')).neg
    exact (((h₁.mul ((hd.const_add 1).pow 2)).mul (hd.const_sub 2)).div
      ((hd.const_sub 1).pow 2) (pow_ne_zero 2 (reg r hr).2.ne')).continuousWithinAt
  · intro r hr
    obtain ⟨hp, hz, hz'⟩ := weak_region hb hm hweak hr
    have hi : M / (2 * r) = 2 * M / r / 4 := by ring
    have hd : -(r * schwIndexRadialDeriv M r) =
        2 * M / r / 2 * (1 + M / (2 * r)) ^ 2 * (2 - M / (2 * r)) /
          (1 - M / (2 * r)) ^ 2 := by
      have hh := (reg r hr).2
      rw [schwIndexRadialDeriv]
      field_simp
    rw [schwIndex_explicit, hd, hi]
    exact schw_jet hz hz'

/-- The two straight-line densities are precisely the functions in SEED. -/
theorem weak_density_eq (γ M b : ℝ) :
    straightDensity (weakGradient γ M) b = deflectionIntegrand γ M b := by
  funext x
  unfold straightDensity weakGradient deflectionIntegrand
  ring

theorem full_density_eq (γ M b : ℝ) :
    straightDensity (opticalIndexRadialDeriv γ M) b = deflectionFullIntegrand γ M b := by
  funext x
  unfold straightDensity opticalIndexRadialDeriv deflectionFullIntegrand
  dsimp only
  rw [show 1 + 2 * (-M / √(x ^ 2 + b ^ 2)) = 1 - 2 * M / √(x ^ 2 + b ^ 2) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SeedCore.V5.B5Bend
end

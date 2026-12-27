import SeedCore.V5.Optics.B5BendPPN
import SeedCore.V5.Optics.B5BendSchwarzschild
import SeedCore.V5.Optics.B5BendSimpleOrbit
import SeedCore.L5_BargmannCounterexampleAndOpticsLink
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Growth beyond the perturbative domain

A quadratic contact of the squared optical radius forces an unbounded
rotation as impact approaches its critical value from above. The
logarithmic lower bound applies to each exterior orbit. Thus the
constant in a first Born error estimate cannot be uniform on the full
open set of scattering impacts.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_BargmannCounterexampleAndOpticsLink
open SeedCore.L5_UnifiedEYMHPlebanski

/-- p is the photon radius, c is the squared critical impact. -/
structure Critical (n : ℝ → ℝ) (p c : ℝ) where
  lo : ℝ
  hi : ℝ
  hp : 0 < p
  hc : 0 < c
  hlo : 0 < lo
  hhi : 0 < hi
  bound : ∀ r, p < r → lo * (r - p) ^ 2 ≤ opticalRadius n r ^ 2 - c ∧
    opticalRadius n r ^ 2 - c ≤ hi * (r - p) ^ 2

namespace Critical

variable {n dn : ℝ → ℝ} {p c b : ℝ} (F : Critical n p c)

def amplitude : ℝ := √c / (2 * p * √F.hi)
def lower (b : ℝ) : ℝ := 2 * F.amplitude * (log p - log (√((b ^ 2 - c) / F.lo))) - π

theorem amplitude_pos : 0 < F.amplitude :=
  div_pos (Real.sqrt_pos.mpr F.hc) (mul_pos (mul_pos two_pos F.hp) (Real.sqrt_pos.mpr F.hhi))

variable (E : Outer n dn b) (h : p < E.cut)

include F h

theorem turn_gap :
    0 < E.radius 0 - p ∧ E.radius 0 - p ≤ √((b ^ 2 - c) / F.lo) ∧ c < b ^ 2 := by
  have hr := h.trans (E.radius_gt 0)
  have he := (F.bound _ hr).1
  rw [E.turn_eq] at he
  refine ⟨sub_pos.mpr hr, Real.le_sqrt_of_sq_le ((le_div_iff₀ F.hlo).mpr ?_), ?_⟩
  · rwa [mul_comm]
  · exact sub_pos.mp ((mul_pos F.hlo (sq_pos_of_pos (sub_pos.mpr hr))).trans_le he)

theorem density_lower {r : ℝ} (hr : E.radius 0 < r) (hu : r ≤ 2 * p) :
    F.amplitude * (r - p)⁻¹ ≤ polarDensity n b r := by
  have h₀ := h.trans ((E.radius_gt 0).trans hr)
  have h₁ := (F.turn_gap E h).2.2
  have h₂ : √c ≤ b := (Real.sqrt_le_iff.mpr ⟨E.hb.le, h₁.le⟩)
  have h₃ : √(opticalRadius n r ^ 2 - b ^ 2) ≤ √F.hi * (r - p) := by
    have hu' := (F.bound r h₀).2
    have hu'' := Real.sqrt_le_sqrt (le_trans (sub_le_sub_left h₁.le _) hu')
    rwa [Real.sqrt_mul F.hhi.le, Real.sqrt_sq (sub_nonneg.mpr h₀.le)] at hu''
  rw [amplitude, ← div_eq_mul_inv, div_div, mul_assoc (2 * p), polarDensity]
  exact div_le_div₀ E.hb.le h₂ (mul_pos (F.hp.trans h₀) (Real.sqrt_pos.mpr (E.radicand_pos hr)))
    (mul_le_mul hu h₃ (Real.sqrt_nonneg _) (mul_pos two_pos F.hp).le)

theorem lower_estimate : F.lower b ≤ E.angle := by
  have hgap := F.turn_gap E h
  have hp := F.hp
  have ha := F.amplitude_pos
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (E.radius 0))] polarDensity n b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg E.hb.le (mul_nonneg ((E.radius_pos 0).trans hr).le (Real.sqrt_nonneg _))
  have hi : F.amplitude * (log p - log (E.radius 0 - p)) ≤
      ∫ r in Ioi (E.radius 0), polarDensity n b r := by
    by_cases hz : E.radius 0 ≤ 2 * p
    · have hcont : ContinuousOn (fun r : ℝ => F.amplitude * (r - p)⁻¹) (Icc (E.radius 0) (2 * p)) :=
        continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ (by
          intro r hr
          exact (sub_pos.mpr ((h.trans (E.radius_gt 0)).trans_le hr.1)).ne'))
      have hs : Ioc (E.radius 0) (2 * p) ⊆ Ioi (E.radius 0) := fun _ h' => h'.1
      have hh := setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (E.polar_integrable.mono_set hs) measurableSet_Ioc
        (fun _ hr => F.density_lower E h hr.1 hr.2)
      have hd := hh.trans (setIntegral_mono_set E.polar_integrable hpos (Eventually.of_forall fun _ h' => hs h'))
      rw [← intervalIntegral.integral_of_le hz, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹),
        show 2 * p - p = p by ring, integral_inv_of_pos hgap.1 hp,
        Real.log_div hp.ne' hgap.1.ne'] at hd
      exact hd
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le
        (sub_nonpos.mpr (Real.log_le_log hp (by linarith)))).trans (integral_nonneg_of_ae hpos)
  have hlog := Real.log_le_log hgap.1 hgap.2.1
  rw [lower, E.polar_formula]
  linarith [mul_le_mul_of_nonneg_left hlog ha.le]

omit h in
theorem lower_tendsto : Tendsto F.lower (𝓝[>] √c) atTop := by
  have hx : Tendsto (fun b : ℝ => b) (𝓝[>] √c) (𝓝 (√c)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun b : ℝ => √((b ^ 2 - c) / F.lo)) (𝓝[>] √c) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Real.sq_sqrt F.hc.le, sub_self, zero_div, Real.sqrt_zero] using!
        (((hx.pow 2).sub_const c).div_const F.lo).sqrt
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr
        ((Real.sqrt_lt' ((Real.sqrt_pos.mpr F.hc).trans hb)).mp hb)) F.hlo)
  have hl := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hz)
  have ht := (hl.atTop_add (tendsto_const_nhds (x := log p))).const_mul_atTop
    (mul_pos two_pos F.amplitude_pos)
  refine (ht.atTop_add (tendsto_const_nhds (x := -π))).congr fun b => ?_
  simp only [Function.comp_def, lower]
  ring

omit h in
theorem born_failure (γ M C : ℝ) :
    ∀ᶠ b in 𝓝[>] √c, (∫ x, deflectionIntegrand γ M b x) + C * (M / b) ^ 2 < F.lower b := by
  have hx : Tendsto (fun b : ℝ => b) (𝓝[>] √c) (𝓝 (√c)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := Real.sqrt_pos.mpr F.hc
  have hs := ((tendsto_const_nhds (x := 2 * (1 + γ) * M)).div hx hp.ne').add
    ((((tendsto_const_nhds (x := M)).div hx hp.ne').pow 2).const_mul C)
  let A := 2 * (1 + γ) * M / √c + C * (M / √c) ^ 2
  filter_upwards [self_mem_nhdsWithin, hs.eventually (eventually_lt_nhds (lt_add_one A)),
    F.lower_tendsto.eventually (eventually_ge_atTop (A + 1))] with b hb hh h'
  rw [deflection_integral_univ γ M (hp.trans hb)]
  exact lt_of_lt_of_le hh h'

end Critical

namespace PPN.Family

variable {γ M : ℝ}

def critical (hγ : -1 < γ) (hM : 0 < M) :
    Critical (index γ M) (photon γ M) (threshold γ M) where
  lo := 1
  hi := 1 + 2 * ((1 + γ) * M + photon γ M) / (photon γ M - 2 * M)
  hp := (mul_pos two_pos hM).trans (photon_gt hγ hM)
  hc := by
    have h₀ := photon_gt hγ hM
    rw [← critical_sq hγ hM]
    exact sq_pos_of_pos (mul_pos ((mul_pos two_pos hM).trans h₀)
      (zero_lt_one.trans_le (index_ge hγ.le hM h₀)))
  hlo := zero_lt_one
  hhi := by
    have ht := sub_pos.mpr (photon_gt hγ hM)
    have hp := (mul_pos two_pos hM).trans (photon_gt hγ hM)
    have ha : 0 < 1 + γ := by linarith
    positivity
  bound := by
    intro r hr
    have ht := photon_gt hγ hM
    have h := ht.trans hr
    have hd := sub_pos.mpr h
    let A := 2 * ((1 + γ) * M + photon γ M)
    have ha : 0 < A := by
      have hp := (mul_pos two_pos hM).trans ht
      have h₁ : 0 < 1 + γ := by linarith
      unfold A
      positivity
    have he : opticalRadius (index γ M) r ^ 2 - threshold γ M =
        (1 + A / (r - 2 * M)) * (r - photon γ M) ^ 2 := by
      apply mul_right_cancel₀ hd.ne'
      rw [factorization hγ.le hM h]
      unfold A
      field_simp
      ring
    rw [he]
    constructor
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (div_pos ha hd).le) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_left ha.le (sub_pos.mpr ht) (by linarith)) _) (sq_nonneg _)

/-- Arbitrarily close to capture there are escaping rays, yet *every*
such ray exceeds any proposed uniform quadratic error bound. -/
theorem critical_born_failure (hγ : -1 < γ) (hM : 0 < M) (C : ℝ) :
    ∀ᶠ b in 𝓝[>] √(threshold γ M),
      Nonempty (Escape (index γ M) (gradient γ M) (2 * M) b) ∧
      ∀ P : Escape (index γ M) (gradient γ M) (2 * M) b,
        Integrable P.rate ∧
        (∫ x, deflectionIntegrand γ M b x) + C * (M / b) ^ 2 < ∫ s, P.rate s := by
  let F := critical hγ hM
  filter_upwards [self_mem_nhdsWithin, F.born_failure γ M C] with b hb hh
  have hp : 0 < b := (Real.sqrt_pos.mpr F.hc).trans hb
  obtain ⟨E, h⟩ := supercritical hγ.le hM hp ((Real.sqrt_lt' hp).mp hb)
  refine ⟨E.scattering_exists ((photon_gt hγ hM).trans h).le, fun P => ?_⟩
  have hr := (P.toRay E).rotation_integral
  exact ⟨hr.1, hh.trans_le ((F.lower_estimate E h).trans_eq hr.2.symm)⟩

end PPN.Family

namespace Schwarzschild

open Trap

variable {M : ℝ}

def critical (hM : 0 < M) : Critical (schwIndex M) (photon M) (27 * M ^ 2) where
  lo := 1 / 4
  hi := 9
  hp := hM.trans (photon_gt hM)
  hc := by positivity
  hlo := by norm_num
  hhi := by norm_num
  bound := by
    intro r hr
    have hp := photon_gt hM
    have hr' := hp.trans hr
    have h₀ := hM.trans hp
    have h₁ := hM.trans hr'
    let z := 1 - M ^ 2 / (4 * r * photon M)
    have hz : 1 / 2 ≤ z ∧ z ≤ 1 := by
      have hw : M ^ 2 / (4 * r * photon M) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_lt_mul_of_pos_right hr' h₀, mul_lt_mul_of_pos_left hp hM]
      exact ⟨by unfold z; linarith, sub_le_self _ (by positivity)⟩
    have hz' : 1 / 4 ≤ z ^ 2 ∧ z ^ 2 ≤ 1 := by constructor <;> nlinarith [hz.1, hz.2]
    have he : areaRadius M r - 3 * M = (r - photon M) * z := by
      rw [← area_at_photon hM]
      unfold areaRadius z
      field_simp
      ring
    have hu : 3 * M ≤ areaRadius M r := by
      rw [← sub_nonneg, he]
      exact mul_nonneg (sub_nonneg.mpr hr.le) (by linarith [hz.1])
    have hd : 0 < areaRadius M r - 2 * M := by linarith
    have hh : 1 ≤ (areaRadius M r + 6 * M) / (areaRadius M r - 2 * M) ∧
        (areaRadius M r + 6 * M) / (areaRadius M r - 2 * M) ≤ 9 := by
      rw [le_div_iff₀ hd, div_le_iff₀ hd]
      constructor <;> linarith
    have hf := schw_factorization h₁ (by linarith : M < 2 * r)
    rw [he, mul_pow] at hf
    let A := (areaRadius M r + 6 * M) / (areaRadius M r - 2 * M)
    have hq : opticalRadius (schwIndex M) r ^ 2 - 27 * M ^ 2 =
        z ^ 2 * A * (r - photon M) ^ 2 := by
      apply mul_right_cancel₀ hd.ne'
      rw [hf]
      have hA : A * (areaRadius M r - 2 * M) = areaRadius M r + 6 * M :=
        div_mul_cancel₀ _ hd.ne'
      linear_combination -((r - photon M) ^ 2 * z ^ 2) * hA
    have hL : 1 / 4 ≤ z ^ 2 * A := hz'.1.trans (le_mul_of_one_le_right (sq_nonneg _) hh.1)
    have hU : z ^ 2 * A ≤ 9 :=
      (mul_le_of_le_one_left (zero_le_one.trans hh.1) hz'.2).trans hh.2
    rw [hq]
    exact ⟨mul_le_mul_of_nonneg_right hL (sq_nonneg _), mul_le_mul_of_nonneg_right hU (sq_nonneg _)⟩

theorem critical_born_failure (hM : 0 < M) (C : ℝ) :
    ∀ᶠ b in 𝓝[>] √(27 * M ^ 2),
      Nonempty (Escape (schwIndex M) (schwIndexRadialDeriv M) (M / 2) b) ∧
      ∀ P : Escape (schwIndex M) (schwIndexRadialDeriv M) (M / 2) b,
        Integrable P.rate ∧
        (∫ x, deflectionIntegrand 1 M b x) + C * (M / b) ^ 2 < ∫ s, P.rate s := by
  let F := critical hM
  filter_upwards [self_mem_nhdsWithin, F.born_failure 1 M C] with b hb hh
  have hp : 0 < b := (Real.sqrt_pos.mpr F.hc).trans hb
  obtain ⟨E, h⟩ := supercritical hM hp ((Real.sqrt_lt' hp).mp hb)
  refine ⟨E.scattering_exists (((half_lt_self hM).trans (photon_gt hM)).trans h).le,
    fun P => ?_⟩
  have hr := (P.toRay E).rotation_integral
  exact ⟨hr.1, hh.trans_le ((F.lower_estimate E h).trans_eq hr.2.symm)⟩

end Schwarzschild
end SeedCore.V5.B5Bend

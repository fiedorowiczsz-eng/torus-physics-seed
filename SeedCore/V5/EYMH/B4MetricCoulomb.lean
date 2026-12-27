import SeedCore.V5.EYMH.B4MetricReduction

/-!
Nonzero exact fields on the regular part of any prescribed reciprocal
background B = A⁻¹.  A time-dependent amplitude a(t) produces the radial
current -a'(t)/r², and a constant amplitude is source free away from r = 0.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

def emptyField : Field := fun _ => ⟨0, 0, 0⟩
def radialE (a : ℝ → ℝ) : Field := fun x => ⟨a (x 0) / x 1 ^ 2, 0, 0⟩
def radialJ (a : ℝ → ℝ) : Current := fun x => ![0, -deriv a (x 0) / x 1 ^ 2, 0, 0]

theorem radialE_diff {x : Point} (hx : Polar x) {a : ℝ → ℝ} (ha : DifferentiableAt ℝ a (x 0)) :
    VecDiff (radialE a) x := by
  have ht : Diff (fun y => a (y 0)) x := by
    intro i
    have hc : DifferentiableAt ℝ a (traceAt i (fun y => y 0) x (x i)) := by
      simpa only [traceAt, Function.update_eq_self] using ha
    exact hc.comp (x i) (diff_coord 0 x i)
  exact ⟨ht.div ((diff_coord 1 x).pow 2) (pow_ne_zero 2 hx.1.ne'), diff_const 0 x, diff_const 0 x⟩

theorem radialE_div {x : Point} (hx : Polar x) (a : ℝ → ℝ) : flatDiv (radialE a) x = 0 := by
  have he : (fun y : Point => y 1 ^ 2 * sine y * (a (y 0) / y 1 ^ 2)) =ᶠ[𝓝 x]
      fun y => sine y * a (y 0) := by
    filter_upwards [hx.near] with y hy
    field_simp [hy.1.ne']
  have hz : pd 1 (fun y => sine y * a (y 0)) x = 0 := by
    simp [pd, trace_fn, sine]
  simp [flatDiv, fluxDiv, fluxField, flux, radialE, pd_congr he 1, hz]

theorem radialE_curl (a : ℝ → ℝ) (x : Point) :
    flatCurl (radialE a) x = ⟨0, 0, 0⟩ := by
  have ht : pd 2 (fun y => a (y 0) / y 1 ^ 2) x = 0 := by simp [pd, trace_fn]
  have hp : pd 3 (fun y => a (y 0) / y 1 ^ 2) x = 0 := by simp [pd, trace_fn]
  simp [flatCurl, loopCurl, lineField, line, radialE, ht, hp]

theorem radialE_time (a : ℝ → ℝ) (x : Point) :
    pd 0 (fun y => a (y 0) / y 1 ^ 2) x = deriv a (x 0) / x 1 ^ 2 := by
  simp [pd, trace_fn, deriv_div_const]

theorem radial_flat_solution {x : Point} (hx : Polar x) {a : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a (x 0)) :
    FlatAt (radialE a) emptyField (radialE a) emptyField (radialJ a x) x := by
  have hz : VecDiff emptyField x := ⟨diff_const 0 x, diff_const 0 x, diff_const 0 x⟩
  have he := radialE_diff hx ha
  have hd : flatDiv emptyField x = 0 := by simp [flatDiv, fluxDiv, fluxField, flux, emptyField]
  have hc : flatCurl emptyField x = ⟨0, 0, 0⟩ := by
    simp [flatCurl, loopCurl, lineField, line, emptyField]
  refine ⟨⟨he, hz⟩, ⟨he, hz⟩, ?_, ?_⟩
  · rw [PhysicalAt, hd, radialE_curl]
    simp [emptyField]
  · rw [PhysicalAt, radialE_div hx, hc]
    simp [radialE, radialJ, radialE_time, neg_div]

theorem reciprocal_radial_solution {A a : ℝ → ℝ} {x : Point} (hx : Polar x)
    (hA : ∀ᶠ r in 𝓝 (x 1), 0 < A r) (ha : DifferentiableAt ℝ a (x 0)) :
    MaxwellAt (areal A (fun r => (A r)⁻¹)).metricField
      (fieldTensor (radialE a) emptyField) (radialJ a) x := by
  let p := areal A (fun r => (A r)⁻¹)
  have hc : p.Chart x := by
    refine ⟨hx.2, ?_⟩
    filter_upwards [lt_mem_nhds hx.1, hA] with r hr hp using ⟨hr, hp, inv_pos.mpr hp, hr⟩
  have he : raised p.metricField (fieldTensor (radialE a) emptyField) =ᶠ[𝓝 x]
      dualTensor (radialE a) emptyField := by
    refine (Profile.density_near hc (radialE a) emptyField).trans ?_
    filter_upwards [hx.near, (radius_tendsto x).eventually hA] with y hy hp
    have hi : (p.index (y 1)).radial = 1 := by
      rw [show p = areal A (fun r => (A r)⁻¹) from rfl, areal_index_eq _ _ hy.1]
      dsimp only [arealIndex]
      rw [Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne', div_one]
    simp [dualTensor, displacement, intensity, Medium.act, Medium.invAct, hi, radialE, emptyField]
  have hj : p.flatSource (radialJ a) x = radialJ a x := by
    have hp := Real.sqrt_pos.mpr hA.self_of_nhds
    dsimp only [p, Profile.flatSource, areal, id_eq]
    rw [Real.sqrt_inv, mul_inv_cancel₀ hp.ne', one_mul, div_self (pow_ne_zero 2 hx.1.ne')]
    simp [radialJ]
  change MaxwellAt p.metricField _ _ x
  rw [flat_of_local_density hx he, Profile.source_eq hc, hj]
  exact radial_flat_solution hx ha

theorem coulomb_vacuum {A : ℝ → ℝ} {x : Point} (hx : Polar x)
    (hA : ∀ᶠ r in 𝓝 (x 1), 0 < A r) (Q : ℝ) :
    MaxwellAt (areal A (fun r => (A r)⁻¹)).metricField
      (fieldTensor (radialE (fun _ => Q)) emptyField) 0 x := by
  have hz : radialJ (fun _ => Q) = 0 := by
    funext y
    rw [four_eq_iff]
    simp [radialJ]
  rw [← hz]
  exact reciprocal_radial_solution hx hA (differentiableAt_const Q)

end SeedCore.V5.B4Metric

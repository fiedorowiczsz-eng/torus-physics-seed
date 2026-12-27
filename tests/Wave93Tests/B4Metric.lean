import SeedCore.V5.EYMH.B4MetricSchwarzschild
import SeedCore.V5.EYMH.B4MetricCoulomb
import SeedCore.V5.EYMH.B4MetricInverse
import SeedCore.V5.EYMH.B4MetricSampling

/-! Independent sign, scale, source, and exterior checks. -/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter SeedCore.L5_UnifiedEYMHPlebanski
open scoped Topology

/- All six independent entries are nonzero. -/
set_option maxHeartbeats 650000 in
example :
    density (metric (1 / 4) 4 2 1) (encode 2 1 ⟨1, 2, -3⟩ ⟨5, 8, -4⟩) =
      !![0, 4, 16, -24;
         -4, 0, -2, -4;
         -16, 2, 0, 5;
         24, 4, -5, 0] := by
  rw [density_frame (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    (areal_counterexample (by norm_num : (0 : ℝ) < 2)).1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [encodeDual, excitation, line, flux, Medium.act, Medium.invAct]

example : ¬ ∃ e m, Realizes (metric (1 / 4) 4 2 1) 2 1 (scalar e) (scalar m) :=
  no_areal_scalar (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/- A time derivative cancels a nonzero radial curl contribution. -/
example (x : Point) :
    ClosedAt (fun y => faraday ⟨0, 0, y 1⟩ ⟨0, y 0, 0⟩) x := by
  rw [closed_faraday]
  norm_num [BalanceAt, fluxDiv, loopCurl, pd_coord]

example (x : Point) :
    ¬ ClosedAt (fun y => faraday ⟨0, 0, y 1⟩ ⟨0, -y 0, 0⟩) x := by
  rw [closed_faraday]
  norm_num [BalanceAt, fluxDiv, loopCurl, pd_coord]

example (x : Point) :
    divFour (fun y => excitation ⟨-y 0, y 2, y 3⟩ ⟨y 3, y 1, y 2⟩) x = ![2, 2, 1, 1] := by
  rw [div_excitation]
  norm_num [BalanceAt, fluxDiv, loopCurl, pd_coord]

/- The area and line factors in Euclidean spherical coordinates matter. -/
example {x : Point} (hx : Polar x) : flatDiv (fun _ => ⟨1, 0, 0⟩) x = 2 / x 1 := by
  have he : pd 1 (fun y => y 1 ^ 2 * sine y) x = 2 * x 1 * sine x := by
    have ht : traceAt 1 (fun y => y 1 ^ 2 * sine y) x = fun t => t ^ 2 * sine x := by
      funext t
      simp [traceAt, sine]
    rw [pd, ht]
    simp
  simp [flatDiv, fluxDiv, fluxField, flux, he]
  field_simp [hx.1.ne', hx.2.ne']

example {x : Point} (hx : Polar x) :
    flatDiv (fun _ => ⟨0, 1, 0⟩) x = Real.cos (x 2) / (x 1 * sine x) := by
  have he : pd 2 (fun y => y 1 * sine y) x = x 1 * Real.cos (x 2) := by
    have ht : traceAt 2 (fun y => y 1 * sine y) x = fun t => x 1 * Real.sin t := by
      funext t
      simp [traceAt, sine]
    rw [pd, ht]
    exact ((Real.hasDerivAt_sin (x 2)).const_mul (x 1)).deriv
  simp [flatDiv, fluxDiv, fluxField, flux, he]
  field_simp [hx.1.ne', hx.2.ne']

/- In the metric A = r⁻², B = 1, the radial permittivity is r.
For the unit radial E the extra derivative of ε contributes 1 to div D. -/
example {x : Point} (hx : Polar x) :
    flatDiv (displacement (arealIndex (fun r => (r ^ 2)⁻¹) (fun _ => 1))
      (fun _ => ⟨1, 0, 0⟩)) x = 3 := by
  let n := arealIndex (fun r => (r ^ 2)⁻¹) (fun _ => 1)
  let E : Field := fun _ => ⟨1, 0, 0⟩
  have hn {r : ℝ} (hr : 0 < r) : (n r).radial = r := by
    change 1 / (Real.sqrt ((r ^ 2)⁻¹) * Real.sqrt 1) = r
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le, Real.sqrt_one, mul_one, one_div, inv_inv]
  have he : (fun y => (fluxField (displacement n E) y).r) =ᶠ[𝓝 x]
      fun y => y 1 ^ 3 * sine y := by
    filter_upwards [hx.near] with y hy
    change y 1 ^ 2 * sine y * ((n (y 1)).radial * 1) = _
    rw [hn hy.1]
    ring
  have hd : pd 1 (fun y => y 1 ^ 3 * sine y) x = 3 * x 1 ^ 2 * sine x := by
    have ht : traceAt 1 (fun y => y 1 ^ 3 * sine y) x = fun t => t ^ 3 * sine x := by
      funext t
      simp [traceAt, sine]
    rw [pd, ht]
    simp
  change flatDiv (displacement n E) x = 3
  unfold flatDiv fluxDiv
  rw [pd_congr he 1, hd]
  simp [fluxField, flux, displacement, Medium.act, E]
  field_simp [hx.1.ne', hx.2.ne']

example {x : Point} (hx : Polar x) :
    MaxwellAt (areal (fun _ => 1 / 4) (fun _ => (1 / 4 : ℝ)⁻¹)).metricField
      (fieldTensor (radialE id) emptyField) (radialJ id) x ∧ radialJ id x 1 < 0 := by
  constructor
  · exact reciprocal_radial_solution (A := fun _ => 1 / 4) hx
      (Eventually.of_forall fun _ => by norm_num) differentiableAt_id
  · change -deriv id (x 0) / x 1 ^ 2 < 0
    rw [deriv_id]
    exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hx.1 2)

example :
    exteriorR 1 0 1 = 9 / 4 ∧ exteriorA 1 0 (9 / 4) = 1 / 9 ∧
    exteriorIndex 1 0 1 = 27 / 4 ∧ schwIndex 1 1 = 27 / 4 := by
  norm_num [exteriorR, exteriorA, exteriorIndex, exteriorSlope, schwIndex_explicit]

end SeedCore.V5.B4Metric

import SeedCore.V5.EYMH.B4MetricIsotropy
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Test family of prescribed exterior metrics, including Reissner–Nordström.
Here K denotes the coefficient of r⁻².  The conclusions concern Maxwell
propagation on that background, independently of any gravitational equations.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

def exteriorA (m K r : ℝ) : ℝ := 1 - 2 * m / r + K / r ^ 2
def exteriorB (m K r : ℝ) : ℝ := (exteriorA m K r)⁻¹
def exteriorR (m K q : ℝ) : ℝ := q + m + (m ^ 2 - K) / (4 * q)
def exteriorSlope (m K q : ℝ) : ℝ := 1 - (m ^ 2 - K) / (4 * q ^ 2)
def exteriorIndex (m K q : ℝ) : ℝ := (exteriorR m K q / q) ^ 2 / exteriorSlope m K q

variable {m K q : ℝ}

theorem exteriorR_deriv (m K : ℝ) {q : ℝ} (hq : 0 < q) :
    HasStrictDerivAt (exteriorR m K) (exteriorSlope m K q) q := by
  have hd : HasStrictDerivAt (fun s : ℝ => 4 * s) 4 q := by
    simpa using (hasStrictDerivAt_id q).const_mul (4 : ℝ)
  have hc := (hasStrictDerivAt_const q (m ^ 2 - K)).fun_div hd (mul_pos (by norm_num : (0 : ℝ) < 4) hq).ne'
  have ha := (hasStrictDerivAt_id q).fun_add (hasStrictDerivAt_const q m)
  refine (ha.fun_add hc).congr_deriv ?_
  unfold exteriorSlope
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv]
  ring

theorem exteriorA_square (hq : 0 < q) (hr : 0 < exteriorR m K q) :
    exteriorA m K (exteriorR m K q) =
      (q * exteriorSlope m K q / exteriorR m K q) ^ 2 := by
  have hpoly : ∀ r : ℝ, 0 < r →
      exteriorA m K r * r ^ 2 = r ^ 2 - 2 * m * r + K := by
    intro r hp
    unfold exteriorA
    field_simp
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hr.ne'), hpoly _ hr]
  unfold exteriorR exteriorSlope
  field_simp
  ring

theorem exterior_isotropic (hq : 0 < q) (hr : 0 < exteriorR m K q)
    (hu : 0 < exteriorSlope m K q) :
    IsotropicAt (exteriorA m K) (exteriorB m K) (exteriorR m K) q := by
  have hp := div_pos (mul_pos hq hu) hr
  have ha : 0 < exteriorA m K (exteriorR m K q) := by
    rw [exteriorA_square hq hr]
    exact pow_pos hp 2
  refine ⟨hq, hr, ha, inv_pos.mpr ha, (exteriorR_deriv m K hq).congr_deriv ?_⟩
  rw [exteriorB, exteriorA_square hq hr, Real.sqrt_inv, Real.sqrt_sq hp.le]
  field_simp

theorem exterior_near (hq : 0 < q) (hr : 0 < exteriorR m K q) (hu : 0 < exteriorSlope m K q) :
    ∀ᶠ t in 𝓝 q, 0 < t ∧ 0 < exteriorR m K t ∧ 0 < exteriorSlope m K t := by
  have hc : ContinuousAt (exteriorSlope m K) q :=
    continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.mul (continuousAt_id.pow 2)) (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hq 2)).ne')
  exact (lt_mem_nhds hq).and
    ((continuousAt_const.eventually_lt (exteriorR_deriv m K hq).hasDerivAt.continuousAt hr).and
    (continuousAt_const.eventually_lt hc hu))

theorem exteriorB_diff {r : ℝ} (hr : 0 < r) (ha : 0 < exteriorA m K r) :
    DifferentiableAt ℝ (exteriorB m K) r := by
  have hd : DifferentiableAt ℝ (exteriorA m K) r :=
    ((differentiableAt_const (1 : ℝ)).sub
      ((differentiableAt_const (2 * m)).div differentiableAt_fun_id hr.ne')).add
      ((differentiableAt_const K).div (differentiableAt_fun_id.pow 2) (pow_ne_zero 2 hr.ne'))
  exact hd.inv ha.ne'

theorem exterior_index_eq (hq : 0 < q) (hr : 0 < exteriorR m K q) (hu : 0 < exteriorSlope m K q) :
    (inRadius (exteriorA m K) (exteriorB m K) (exteriorR m K)).index q =
      scalar (exteriorIndex m K q) := by
  have hp := div_pos (mul_pos hq hu) hr
  rw [(exterior_isotropic hq hr hu).index_eq, isoLapse, exteriorA_square hq hr,
    Real.sqrt_sq hp.le, exteriorIndex]
  congr 1
  field_simp

theorem exterior_maxwell_iff {x : Point} (hx : Polar x) (hr : 0 < exteriorR m K (x 1))
    (hu : 0 < exteriorSlope m K (x 1)) {F : Tensor}
    (hs : ∀ᶠ y in 𝓝 (radialMap (exteriorR m K) x), Skew (F y)) (J : Current) :
    MaxwellAt (areal (exteriorA m K) (exteriorB m K)).metricField F J
      (radialMap (exteriorR m K) x) ↔
      OpticalAt (fun q => scalar (exteriorIndex m K q))
        (readE (pull (exteriorR m K) F)) (readB (pull (exteriorR m K) F))
        ((inRadius (exteriorA m K) (exteriorB m K) (exteriorR m K)).flatSource
          (pullCurrent (exteriorR m K) J) x) x := by
  have hc := exterior_near hx.1 hr hu
  have hi : LocalIsotropy (exteriorA m K) (exteriorB m K) (exteriorR m K) (x 1) :=
    hc.mono fun _ h => exterior_isotropic h.1 h.2.1 h.2.2
  have hd := exteriorB_diff hr hi.self_of_nhds.aPos
  refine radial_medium_iff (hi.regular hd) (hi.chart hx.2) ?_ hs J
  filter_upwards [hc] with t ht using exterior_index_eq ht.1 ht.2.1 ht.2.2

end SeedCore.V5.B4Metric

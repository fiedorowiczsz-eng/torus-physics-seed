import SeedCore.V5.EYMH.B4MetricReparametrize
import SeedCore.V5.EYMH.B4MetricRigidity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Derivation of the isotropic radius equation.  Matching the radial and angular
scale factors forces R'(q) = R(q)/(q√B(R(q))) on orientation-preserving charts.
The actual construction of R by quadrature and inversion is given separately.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

theorem scalar_pull_iff {a b r q u : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hq : 0 < q) (hu : 0 < u) :
    (∃ n, optics a (b * u ^ 2) r q = scalar n) ↔ u = r / (q * Real.sqrt b) := by
  have hs := Real.sqrt_pos.mpr hb
  have he : b * u ^ 2 * q ^ 2 = (u * (q * Real.sqrt b)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hb.le]
    ring
  rw [optics_scalar_iff ha (mul_pos hb (pow_pos hu 2)) hq, he, eq_div_iff (mul_pos hq hs).ne']
  constructor
  · intro h
    have hh := congrArg Real.sqrt h
    rw [Real.sqrt_sq hr.le, Real.sqrt_sq (mul_pos hu (mul_pos hq hs)).le] at hh
    exact hh.symm
  · intro h
    rw [h]

theorem scalar_metric_pull_iff {a b r q u σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hq : 0 < q) (hu : 0 < u) (hs : 0 < σ) :
    (∃ e m, Realizes (covariant u (metric a b r σ)) q σ (scalar e) (scalar m)) ↔
      u = r / (q * Real.sqrt b) := by
  rw [covariant_metric, scalar_realization_iff ha (mul_pos hb (pow_pos hu 2)) hr hq hs,
    ← optics_scalar_iff ha (mul_pos hb (pow_pos hu 2)) hq, scalar_pull_iff ha hb hr hq hu]

structure IsotropicAt (A B R : ℝ → ℝ) (q : ℝ) : Prop where
  qPos : 0 < q
  rPos : 0 < R q
  aPos : 0 < A (R q)
  bPos : 0 < B (R q)
  ode : HasStrictDerivAt R (R q / (q * Real.sqrt (B (R q)))) q

abbrev LocalIsotropy (A B R : ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 q, IsotropicAt A B R t

def isoLapse (A R : ℝ → ℝ) (q : ℝ) : ℝ := Real.sqrt (A (R q))
def isoPsi (R : ℝ → ℝ) (q : ℝ) : ℝ := Real.sqrt (R q / q)

variable {A B R : ℝ → ℝ} {q : ℝ}

theorem IsotropicAt.deriv_pos (h : IsotropicAt A B R q) : 0 < deriv R q := by
  rw [h.ode.hasDerivAt.deriv]
  exact div_pos h.rPos (mul_pos h.qPos (Real.sqrt_pos.mpr h.bPos))

theorem IsotropicAt.good (h : IsotropicAt A B R q) : (inRadius A B R).Good q :=
  ⟨h.qPos, h.aPos, mul_pos h.bPos (pow_pos h.deriv_pos 2), h.rPos⟩

theorem IsotropicAt.radial_eq (h : IsotropicAt A B R q) :
    B (R q) * deriv R q ^ 2 = (R q / q) ^ 2 := by
  rw [h.ode.hasDerivAt.deriv, div_pow, mul_pow, Real.sq_sqrt h.bPos.le, div_pow]
  field_simp [h.qPos.ne', h.bPos.ne']

theorem IsotropicAt.psi_sq (h : IsotropicAt A B R q) : isoPsi R q ^ 2 = R q / q :=
  Real.sq_sqrt (div_pos h.rPos h.qPos).le

theorem IsotropicAt.metric_eq (h : IsotropicAt A B R q) (σ : ℝ) :
    covariant (deriv R q) (metric (A (R q)) (B (R q)) (R q) σ) =
      metric (isoLapse A R q ^ 2) (isoPsi R q ^ 4) (q * isoPsi R q ^ 2) σ := by
  have hp : isoPsi R q ^ 4 = (R q / q) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h.psi_sq]
  rw [covariant_metric, h.radial_eq, hp, h.psi_sq, mul_div_cancel₀ _ h.qPos.ne',
    isoLapse, Real.sq_sqrt h.aPos.le]

theorem IsotropicAt.index_eq (h : IsotropicAt A B R q) :
    (inRadius A B R).index q = scalar ((R q / q) / isoLapse A R q) := by
  obtain ⟨n, hn⟩ := (scalar_pull_iff h.aPos h.bPos h.rPos h.qPos h.deriv_pos).mpr
    h.ode.hasDerivAt.deriv
  have ht := congrArg Medium.tangent hn
  change Real.sqrt (B (R q) * deriv R q ^ 2) / isoLapse A R q = n at ht
  rw [h.radial_eq, Real.sqrt_sq (div_pos h.rPos h.qPos).le] at ht
  rw [ht]
  exact hn

theorem LocalIsotropy.regular (h : LocalIsotropy A B R q)
    (hb : DifferentiableAt ℝ B (R q)) : RadialRegular R q := by
  have hi := h.self_of_nhds
  have hd := hi.ode.hasDerivAt.differentiableAt
  refine ⟨hi.ode.congr_deriv hi.ode.hasDerivAt.deriv.symm, hi.deriv_pos, ?_⟩
  have he : deriv R =ᶠ[𝓝 q] fun t => R t / (t * Real.sqrt (B (R t))) := by
    filter_upwards [h] with t ht using ht.ode.hasDerivAt.deriv
  apply he.differentiableAt_iff.mpr
  have hs : DifferentiableAt ℝ (fun t => Real.sqrt (B (R t))) q :=
    (hb.comp q hd).sqrt hi.bPos.ne'
  exact hd.div (differentiableAt_fun_id.mul hs)
    (mul_pos hi.qPos (Real.sqrt_pos.mpr hi.bPos)).ne'

theorem LocalIsotropy.chart {x : Point} (h : LocalIsotropy A B R (x 1)) (hs : 0 < sine x) :
    (inRadius A B R).Chart x := ⟨hs, h.mono fun _ hy => hy.good⟩

end SeedCore.V5.B4Metric

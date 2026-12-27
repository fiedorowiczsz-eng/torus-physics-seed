import SeedCore.V5.EYMH.B4MetricQuadrature
import SeedCore.L5_UnifiedEYMHPlebanski

/-!
Comparison with the functions of SeedCore.L5_UnifiedEYMHPlebanski.  Use the
positive lapse √A and ψ = √(R/q).  Both the coefficients and the scalar
index are identified only after computing the full spherical density.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter SeedCore.L5_UnifiedEYMHPlebanski
open scoped Topology

def seedIndex (A R : ℝ → ℝ) (q : ℝ) : Medium :=
  scalar (isoOpticalIndex (isoLapse A R q) (isoPsi R q))

def seedSource (A R : ℝ → ℝ) (J : Current) (x : Point) : Ix → ℝ :=
  let q := x 1
  let w := isoMetricDetSqrt (isoLapse A R q) (isoPsi R q)
  ![w * J x 0, w * J x 1, w * q * J x 2, w * q * sine x * J x 3]

def seedD (A R : ℝ → ℝ) (E : Field) : Field := fun y =>
  (scalar (plebanskiEps (isoLapse A R (y 1)) (isoPsi R (y 1)))).act (E y)

def seedH (A R : ℝ → ℝ) (M : Field) : Field := fun y =>
  (scalar (plebanskiMuInv (isoLapse A R (y 1)) (isoPsi R (y 1)))).act (M y)

/-- Euclidean Maxwell PDE with precisely the continuum constitutive functions of SEED. -/
def PlebanskiAt (A R : ℝ → ℝ) (E M : Field) (J : Current) (x : Point) : Prop :=
  FlatAt E M (seedD A R E) (seedH A R M) (seedSource A R J x) x

variable {A B R : ℝ → ℝ} {q : ℝ} {x : Point}

theorem IsotropicAt.seed_index (h : IsotropicAt A B R q) :
    (inRadius A B R).index q = seedIndex A R q := by
  rw [h.index_eq, seedIndex, isoOpticalIndex, h.psi_sq]

theorem IsotropicAt.seed_laws (h : IsotropicAt A B R q) :
    (inRadius A B R).index q = scalar (plebanskiEps (isoLapse A R q) (isoPsi R q)) ∧
    (∀ M : Vec, ((inRadius A B R).index q).invAct M =
      (scalar (plebanskiMuInv (isoLapse A R q) (isoPsi R q))).act M) ∧
    plebanskiEps (isoLapse A R q) (isoPsi R q) *
      plebanskiMuInv (isoLapse A R q) (isoPsi R q) = 1 := by
  have ha : 0 < isoLapse A R q := Real.sqrt_pos.mpr h.aPos
  have hp : 0 < isoPsi R q := Real.sqrt_pos.mpr (div_pos h.rPos h.qPos)
  obtain ⟨he, hm, hu⟩ := plebanski_constitutive_exact ha.ne' hp.ne'
  refine ⟨?_, ?_, hu⟩
  · rw [he]
    exact h.seed_index
  · intro M
    rw [h.seed_index, hm]
    rfl

theorem IsotropicAt.source_factor (h : IsotropicAt A B R q) :
    Real.sqrt (A (R q)) * Real.sqrt (B (R q) * deriv R q ^ 2) * R q ^ 2 / q ^ 2 =
      isoMetricDetSqrt (isoLapse A R q) (isoPsi R q) := by
  have hp : isoPsi R q ^ 6 = (R q / q) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, h.psi_sq]
  rw [h.radial_eq, Real.sqrt_sq (div_pos h.rPos h.qPos).le, isoMetricDetSqrt, hp, isoLapse]
  field_simp [h.qPos.ne']

theorem IsotropicAt.seed_source (h : IsotropicAt A B R (x 1)) (J : Current) :
    (inRadius A B R).flatSource J x = seedSource A R J x := by
  dsimp only [Profile.flatSource, inRadius, seedSource, Function.comp_apply]
  rw [h.source_factor]

theorem LocalIsotropy.seed_density (h : LocalIsotropy A B R (x 1)) (hs : 0 < sine x)
    (E M : Field) :
    raised (inRadius A B R).metricField (fieldTensor E M) =ᶠ[𝓝 x]
      dualTensor (seedD A R E) (seedH A R M) := by
  refine (Profile.density_near (h.chart hs) E M).trans ?_
  filter_upwards [(radius_tendsto x).eventually h] with y hy
  obtain ⟨he, hm, _⟩ := hy.seed_laws
  dsimp only [dualTensor, displacement, intensity, seedD, seedH]
  rw [hm, he]

theorem isotropic_plebanski_iff (h : LocalIsotropy A B R (x 1)) (hs : 0 < sine x)
    (E M : Field) (J : Current) :
    MaxwellAt (inRadius A B R).metricField (fieldTensor E M) J x ↔
      PlebanskiAt A R E M J x := by
  have hc := h.chart hs
  unfold PlebanskiAt
  rw [flat_of_local_density hc.polar (h.seed_density hs E M),
    Profile.source_eq hc, h.self_of_nhds.seed_source]

/-- From the original areal tensor equations to the scalar SEED index. -/
theorem seed_index_maxwell_iff (h : LocalIsotropy A B R (x 1)) (hs : 0 < sine x)
    (hb : DifferentiableAt ℝ B (R (x 1))) {F : Tensor}
    (hf : ∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) (J : Current) :
    MaxwellAt (areal A B).metricField F J (radialMap R x) ↔
      OpticalAt (seedIndex A R) (readE (pull R F)) (readB (pull R F))
        (seedSource A R (pullCurrent R J) x) x := by
  have hc := h.chart hs
  have hr := h.regular hb
  have hi : (inRadius A B R).index =ᶠ[𝓝 (x 1)] seedIndex A R := by
    filter_upwards [h] with t ht using ht.seed_index
  rw [radial_maxwell_iff hr hc hf, ← h.self_of_nhds.seed_source]
  exact (maxwell_congr EventuallyEq.rfl (read_back hc.polar (pull_skew hr hf)).symm _).trans
    (Profile.optical_in_chart hc hi _ _ _)

/-- The same equivalence using ε and μ⁻¹ of the base module inside the derivatives. -/
theorem areal_plebanski_iff (h : LocalIsotropy A B R (x 1)) (hs : 0 < sine x)
    (hb : DifferentiableAt ℝ B (R (x 1))) {F : Tensor}
    (hf : ∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) (J : Current) :
    MaxwellAt (areal A B).metricField F J (radialMap R x) ↔
      PlebanskiAt A R (readE (pull R F)) (readB (pull R F)) (pullCurrent R J) x := by
  have hc := h.chart hs
  have hr := h.regular hb
  rw [radial_maxwell_iff hr hc hf]
  exact (maxwell_congr EventuallyEq.rfl (read_back hc.polar (pull_skew hr hf)).symm _).trans
    (isotropic_plebanski_iff h hs _ _ _)

/-- No chart supplied as input.  The constructed coordinate works on an open
radial neighborhood, for every regular angle and every two-form and current. -/
theorem local_plebanski {r₀ q₀ : ℝ} (hr : 0 < r₀) (hq : 0 < q₀)
    (ha : 0 < A r₀) (hb : 0 < B r₀) (hca : ContinuousAt A r₀)
    (hdb : ∀ᶠ r in 𝓝 r₀, DifferentiableAt ℝ B r) :
    ∃ R : ℝ → ℝ, R q₀ = r₀ ∧ LocalIsotropy A B R q₀ ∧
      ∀ᶠ t in 𝓝 q₀, ∀ y : Point, y 1 = t → 0 < sine y → ∀ F : Tensor,
        (∀ᶠ z in 𝓝 (radialMap R y), Skew (F z)) → ∀ J : Current,
        (MaxwellAt (areal A B).metricField F J (radialMap R y) ↔
          PlebanskiAt A R (readE (pull R F)) (readB (pull R F)) (pullCurrent R J) y) := by
  obtain ⟨R, h0, hi, _, _⟩ := isotropic_radius_exists hr hq ha hb hca
    (hdb.mono fun _ h => h.continuousAt)
  refine ⟨R, h0, hi, ?_⟩
  have hd : ∀ᶠ t in 𝓝 q₀, DifferentiableAt ℝ B (R t) := by
    apply hi.self_of_nhds.ode.hasDerivAt.continuousAt.eventually
    rwa [h0]
  filter_upwards [hi.eventually_nhds, hd] with t ht hd'
  rintro y rfl hs F hf J
  exact areal_plebanski_iff ht hs hd' hf J

end SeedCore.V5.B4Metric

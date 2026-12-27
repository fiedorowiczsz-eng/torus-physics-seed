import SeedCore.V5.EYMH.B4MetricSeed

/-!
Reconstruction from arbitrary flat optical E, B and physical charge/current.
The inverse change of coordinates recovers both the two-form and the source.
The construction is local and employs the same quadrature as the forward map.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter SeedCore.L5_UnifiedEYMHPlebanski
open scoped Topology

variable {A B R P : ℝ → ℝ} {x : Point} {q : ℝ}

theorem IsotropicAt.inverse_deriv (h : IsotropicAt A B R q)
    (hp : ∀ᶠ t in 𝓝 q, P (R t) = t) : deriv P (R q) = (deriv R q)⁻¹ := by
  have hd : HasStrictDerivAt R (deriv R q) q :=
    h.ode.congr_deriv h.ode.hasDerivAt.deriv.symm
  exact (hd.to_local_left_inverse h.deriv_pos.ne' hp).hasDerivAt.deriv

theorem factor_inverse {u : ℝ} (hu : 0 < u) (i : Ix) :
    factor u i * factor u⁻¹ i = 1 := by
  by_cases hi : i = 1
  · simp [factor, hi, hu.ne']
  · simp [factor, hi]

theorem IsotropicAt.pull_inverse (h : IsotropicAt A B R (x 1))
    (hp : ∀ᶠ t in 𝓝 (x 1), P (R t) = t) (F : Tensor) : pull R (pull P F) x = F x := by
  ext i j
  simp only [pull, covariant, Matrix.of_apply, radialMap_one, radialMap_inverse hp.self_of_nhds,
    h.inverse_deriv hp]
  let u := deriv R (x 1)
  calc
    _ = (factor u i * factor u⁻¹ i) * (factor u j * factor u⁻¹ j) * F x i j := by
      dsimp only [u]
      ring
    _ = _ := by
      rw [factor_inverse h.deriv_pos i, factor_inverse h.deriv_pos j, one_mul, one_mul]

theorem IsotropicAt.current_inverse (h : IsotropicAt A B R (x 1))
    (hp : ∀ᶠ t in 𝓝 (x 1), P (R t) = t) (J : Current) :
    pullCurrent R (pullCurrent P J) x = J x := by
  funext i
  simp only [pullCurrent, radialMap_one, radialMap_inverse hp.self_of_nhds, h.inverse_deriv hp]
  rw [div_div, mul_comm, factor_inverse h.deriv_pos, div_one]

/-- Recover contravariant current components from physical flat sources. -/
def coordinateCurrent (A R : ℝ → ℝ) (S : Current) : Current := fun y =>
  let t := y 1
  let w := isoMetricDetSqrt (isoLapse A R t) (isoPsi R t)
  ![S y 0 / w, S y 1 / w, S y 2 / (w * t), S y 3 / (w * t * sine y)]

theorem IsotropicAt.source_inverse (h : IsotropicAt A B R (x 1)) (hs : 0 < sine x)
    (S : Current) : seedSource A R (coordinateCurrent A R S) x = S x := by
  have ha : 0 < isoLapse A R (x 1) := Real.sqrt_pos.mpr h.aPos
  have hp : 0 < isoPsi R (x 1) := Real.sqrt_pos.mpr (div_pos h.rPos h.qPos)
  have hw : 0 < isoMetricDetSqrt (isoLapse A R (x 1)) (isoPsi R (x 1)) :=
    mul_pos ha (pow_pos hp 6)
  have hwq := mul_pos hw h.qPos
  rw [four_eq_iff]
  exact ⟨mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw.ne',
    mul_div_cancel₀ _ hwq.ne', mul_div_cancel₀ _ (mul_pos hwq hs).ne'⟩

theorem maxwell_current_congr {J K : Current} (hj : J x = K x) (g F : Tensor) :
    MaxwellAt g F J x ↔ MaxwellAt g F K x := by
  have he : sourceDensity g J x = sourceDensity g K x := by
    funext i
    unfold sourceDensity
    rw [hj]
  unfold MaxwellAt
  rw [he]

/-- Starting with arbitrary flat fields and sources, reconstruct an areal
Maxwell field and its current.  No input is required to be an image field. -/
theorem reconstruct_plebanski_iff (h : LocalIsotropy A B R (x 1)) (hs : 0 < sine x)
    (hb : DifferentiableAt ℝ B (R (x 1))) (hp : ∀ᶠ t in 𝓝 (x 1), P (R t) = t)
    (E M : Field) (S : Current) :
    MaxwellAt (areal A B).metricField (pull P (fieldTensor E M))
      (pullCurrent P (coordinateCurrent A R S)) (radialMap R x) ↔
      FlatAt E M (seedD A R E) (seedH A R M) (S x) x := by
  have hf : ∀ᶠ y in 𝓝 (radialMap R x), Skew (pull P (fieldTensor E M) y) :=
    Eventually.of_forall fun _ => covariant_skew _ (faraday_skew _ _)
  have he : pull R (pull P (fieldTensor E M)) =ᶠ[𝓝 x] fieldTensor E M := by
    filter_upwards [(radius_tendsto x).eventually h, (radius_tendsto x).eventually hp.eventually_nhds]
      with y hy hpy using IsotropicAt.pull_inverse (x := y) hy hpy (fieldTensor E M)
  have hj := h.self_of_nhds.current_inverse hp (coordinateCurrent A R S)
  rw [radial_maxwell_iff (h.regular hb) (h.chart hs) hf,
    maxwell_congr EventuallyEq.rfl he, maxwell_current_congr hj,
    isotropic_plebanski_iff h hs, PlebanskiAt, h.self_of_nhds.source_inverse hs]

theorem local_reconstruction {r₀ q₀ : ℝ} (hr : 0 < r₀) (hq : 0 < q₀)
    (ha : 0 < A r₀) (hb : 0 < B r₀) (hca : ContinuousAt A r₀)
    (hdb : ∀ᶠ r in 𝓝 r₀, DifferentiableAt ℝ B r) :
    ∃ R : ℝ → ℝ, R q₀ = r₀ ∧ LocalIsotropy A B R q₀ ∧
      ∀ᶠ t in 𝓝 q₀, ∀ y : Point, y 1 = t → 0 < sine y → ∀ (E M : Field) (S : Current),
        (MaxwellAt (areal A B).metricField (pull (isoRadius B r₀ q₀) (fieldTensor E M))
          (pullCurrent (isoRadius B r₀ q₀) (coordinateCurrent A R S)) (radialMap R y) ↔
          FlatAt E M (seedD A R E) (seedH A R M) (S y) y) := by
  obtain ⟨R, h0, hi, _, hp⟩ := isotropic_radius_exists hr hq ha hb hca
    (hdb.mono fun _ h => h.continuousAt)
  refine ⟨R, h0, hi, ?_⟩
  have hd : ∀ᶠ t in 𝓝 q₀, DifferentiableAt ℝ B (R t) := by
    apply hi.self_of_nhds.ode.hasDerivAt.continuousAt.eventually
    rwa [h0]
  filter_upwards [hi.eventually_nhds, hp.eventually_nhds, hd] with t ht ht' hd'
  rintro y rfl hs E M S
  exact reconstruct_plebanski_iff ht hs hd' ht' E M S

end SeedCore.V5.B4Metric

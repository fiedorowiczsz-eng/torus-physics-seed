import SeedCore.V5.EYMH.B4MetricInverse

/-!
The radial quadrature is global on a connected static interval.
Its image need not exhaust the positive half-line. The scale of
the isotropic coordinate is the sole freedom of normalization.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Optics
open SeedCore.V5.B4Metric Set Filter
open scoped Topology

structure Static (I : Set ℝ) (A B : ℝ → ℝ) : Prop where
  domain : IsOpen I
  connected : OrdConnected I
  positive : ∀ r ∈ I, 0 < r
  lapse : ∀ r ∈ I, 0 < A r
  radial : ∀ r ∈ I, 0 < B r
  regular : ContinuousOn B I

structure Chart (I J : Set ℝ) (A B P R : ℝ → ℝ) : Prop where
  domain : IsOpen J
  connected : OrdConnected J
  increasing : StrictMonoOn P I
  reaches : MapsTo P I J
  returns : MapsTo R J I
  left : LeftInvOn R P I
  right : RightInvOn R P J
  locally : ∀ q ∈ J, IsotropicAt A B R q

variable {I J : Set ℝ} {A B P R : ℝ → ℝ} {r₀ q₀ : ℝ}

theorem Chart.local_iso (h : Chart I J A B P R) {q : ℝ} (hq : q ∈ J) :
    LocalIsotropy A B R q := by
  filter_upwards [h.domain.mem_nhds hq] using h.locally

theorem Chart.unique_radius (h : Chart I J A B P R) {r : ℝ} (hr : r ∈ I) :
    ∃! q : ℝ, q ∈ J ∧ R q = r := by
  refine ⟨P r,⟨h.reaches hr,h.left hr⟩,?_⟩
  rintro q ⟨hq,rfl⟩
  exact (h.right hq).symm

theorem Static.forward (h : Static I A B) (h₀ : r₀ ∈ I) (q₀ : ℝ) (r : ℝ) (hr : r ∈ I) :
    HasStrictDerivAt (isoRadius B r₀ q₀)
      (isoRadius B r₀ q₀ r * Real.sqrt (B r) / r) r := by
  let k := fun s => Real.sqrt (B s) / s
  have hc : ContinuousOn k I := h.regular.sqrt.div continuousOn_id (fun t ht =>
    (h.positive t ht).ne')
  have hint : IntervalIntegrable k MeasureTheory.volume r₀ r :=
    (hc.mono (h.connected.uIcc_subset h₀ hr)).intervalIntegrable
  have hd := intervalIntegral.integral_hasStrictDerivAt_right hint
    (hc.stronglyMeasurableAtFilter h.domain r hr) (hc.continuousAt (h.domain.mem_nhds hr))
  refine (hd.exp.const_mul q₀).congr_deriv ?_
  dsimp only [k, isoRadius]
  ring

theorem Static.scale (h : Static I A B) (h₀ : r₀ ∈ I) (hq : 0 < q₀)
    (hp : ∀ r ∈ I, HasDerivAt P (P r * Real.sqrt (B r) / r) r) :
    ∀ r ∈ I, P r = (P r₀ / q₀) * isoRadius B r₀ q₀ r := by
  let Q := isoRadius B r₀ q₀
  have hd (t) (ht : t ∈ I) : HasDerivAt (P / Q) 0 t := by
    refine ((hp t ht).div (h.forward h₀ q₀ t ht).hasDerivAt
      (isoRadius_pos B r₀ t hq).ne').congr_deriv ?_
    ring
  intro r hr
  have hc := h.domain.is_const_of_deriv_eq_zero
    (isPreconnected_iff_ordConnected.mpr h.connected)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hr h₀
  change P r / Q r = P r₀ / Q r₀ at hc
  rw [show Q r₀ = q₀ from isoRadius_base _ _ _] at hc
  exact (div_eq_iff (isoRadius_pos B r₀ r hq).ne').mp hc

theorem Static.chart (h : Static I A B) (h₀ : r₀ ∈ I) (hq : 0 < q₀) :
    let Q := isoRadius B r₀ q₀
    Chart I (Q '' I) A B Q (Function.invFunOn Q I) := by
  intro Q
  have hp (r : ℝ) : 0 < Q r := isoRadius_pos B r₀ r hq
  have hd := h.forward h₀ q₀
  have hn (r) (hr : r ∈ I) : 0 < Q r * Real.sqrt (B r) / r :=
    div_pos (mul_pos (hp r) (Real.sqrt_pos.mpr (h.radial r hr))) (h.positive r hr)
  have hc : ContinuousOn Q I := fun r hr => (hd r hr).hasDerivAt.continuousAt.continuousWithinAt
  have hm : StrictMonoOn Q I := strictMonoOn_of_deriv_pos h.connected.convex hc
    (fun r hr => by
      have hh := interior_subset hr
      rw [(hd r hh).hasDerivAt.deriv]
      exact hn r hh)
  have hl := hm.injOn.leftInvOn_invFunOn
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,
    ((isPreconnected_iff_ordConnected.mpr h.connected).image Q hc).ordConnected,hm,
    mapsTo_image _ _,?_,hl,?_,?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    rw [← (hd r hr).map_nhds_eq (hn r hr).ne']
    exact image_mem_map (h.domain.mem_nhds hr)
  · rintro _ ⟨r, hr, rfl⟩
    rwa [hl hr]
  · rintro _ ⟨r, hr, rfl⟩
    rw [hl hr]
  rintro _ ⟨r, hr, rfl⟩
  have he : ∀ᶠ t in 𝓝 r, Function.invFunOn Q I (Q t) = t := by
    filter_upwards [h.domain.mem_nhds hr] with t ht using hl ht
  have hR := (hd r hr).to_local_left_inverse (hn r hr).ne' he
  refine ⟨hp r,?_,?_,?_,?_⟩
  · rw [hl hr]
    exact h.positive r hr
  · rw [hl hr]
    exact h.lapse r hr
  · rw [hl hr]
    exact h.radial r hr
  rw [hl hr]
  simpa only [inv_div] using hR

end SeedCore.V5.B4Optics

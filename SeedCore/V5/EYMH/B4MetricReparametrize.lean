import SeedCore.V5.EYMH.B4MetricCovariance
import SeedCore.V5.EYMH.B4MetricReduction

/-!
The four-dimensional sourced Maxwell equations commute with the radial
change of chart.  The old point is (t,R(q),θ,φ) and the new point (t,q,θ,φ).
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

def inRadius (A B R : ℝ → ℝ) : Profile :=
  ⟨A ∘ R, fun q => B (R q) * deriv R q ^ 2, R⟩

theorem inRadius_metric (A B R : ℝ → ℝ) :
    (inRadius A B R).metricField = pull R (areal A B).metricField := by
  funext x
  simp only [pull, Profile.metricField, inRadius, areal, radialMap_one, sine_radialMap,
    id_eq, Function.comp_apply, covariant_metric]

theorem inRadius_original_good {A B R : ℝ → ℝ} {q : ℝ} (h : (inRadius A B R).Good q) :
    (areal A B).Good (R q) :=
  ⟨h.2.2.2, h.2.1, pos_of_mul_pos_left h.2.2.1 (sq_nonneg (deriv R q)), h.2.2.2⟩

theorem raised_change {A B R : ℝ → ℝ} {x : Point} (h : RadialRegular R (x 1))
    (hc : (inRadius A B R).Chart x) (F : Tensor) :
    raised (inRadius A B R).metricField (pull R F) =ᶠ[𝓝 x]
      pullWeight R (raised (areal A B).metricField F) := by
  filter_upwards [hc.polar.near, (radius_tendsto x).eventually hc.2,
    (radius_tendsto x).eventually h.eventually_pos] with y hy hg hu
  have hp := inRadius_original_good hg
  simp only [raised, pull, pullWeight, Profile.metricField, inRadius, areal,
    radialMap_one, sine_radialMap, id_eq, Function.comp_apply]
  exact density_change hp.2.1 hp.2.2.1 hp.1 hy.2 hu _

theorem source_change {A B R : ℝ → ℝ} {x : Point} (h : RadialRegular R (x 1))
    (hc : (inRadius A B R).Chart x) (J : Current) (i : Ix) :
    sourceDensity (inRadius A B R).metricField (pullCurrent R J) x i =
      deriv R (x 1) / factor (deriv R (x 1)) i *
        sourceDensity (areal A B).metricField J (radialMap R x) i := by
  have hp := inRadius_original_good hc.2.self_of_nhds
  simp only [sourceDensity, pullCurrent, Profile.metricField, inRadius, areal,
    radialMap_one, sine_radialMap, id_eq, Function.comp_apply]
  have ha : 0 < A (R (x 1)) := hp.2.1
  have hb : 0 < B (R (x 1)) := hp.2.2.1
  rw [volume_change ha hb hc.1 h.pos]
  ring

theorem radial_maxwell_iff {A B R : ℝ → ℝ} {x : Point}
    (h : RadialRegular R (x 1)) (hc : (inRadius A B R).Chart x)
    {F : Tensor} (hs : ∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) (J : Current) :
    MaxwellAt (areal A B).metricField F J (radialMap R x) ↔
      MaxwellAt (inRadius A B R).metricField (pull R F) (pullCurrent R J) x := by
  have he := raised_change h hc F
  have hw : ∀ᶠ y in 𝓝 (radialMap R x), Skew (raised (areal A B).metricField F y) := by
    filter_upwards [hs] with y hy using density_skew _ hy
  unfold MaxwellAt
  rw [and_iff_right hs, and_iff_right (pull_skew h hs), pull_diff_iff h, tensorDiff_congr he,
    pullWeight_diff_iff h, divFour_congr he]
  refine and_congr_right fun hf => and_congr_right fun ht =>
    and_congr (closed_pull_iff h hs hf).symm ?_
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [divFour_pullWeight h hw ht, source_change h hc]
  exact (mul_right_inj' (div_pos h.pos (factor_pos h.pos i)).ne').symm

/-- Directly from the original areal PDE to a flat medium in the new chart. -/
theorem radial_optics_iff {A B R : ℝ → ℝ} {x : Point}
    (h : RadialRegular R (x 1)) (hc : (inRadius A B R).Chart x)
    {F : Tensor} (hs : ∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) (J : Current) :
    MaxwellAt (areal A B).metricField F J (radialMap R x) ↔
      OpticalAt (inRadius A B R).index (readE (pull R F)) (readB (pull R F))
        ((inRadius A B R).flatSource (pullCurrent R J) x) x :=
  (radial_maxwell_iff h hc hs J).trans
    (tensor_maxwell_iff hc (pull_skew h hs) (pullCurrent R J))

theorem radial_medium_iff {A B R n : ℝ → ℝ} {x : Point}
    (h : RadialRegular R (x 1)) (hc : (inRadius A B R).Chart x)
    (hn : (inRadius A B R).index =ᶠ[𝓝 (x 1)] fun q => scalar (n q))
    {F : Tensor} (hs : ∀ᶠ y in 𝓝 (radialMap R x), Skew (F y)) (J : Current) :
    MaxwellAt (areal A B).metricField F J (radialMap R x) ↔
      OpticalAt (fun q => scalar (n q)) (readE (pull R F)) (readB (pull R F))
        ((inRadius A B R).flatSource (pullCurrent R J) x) x := by
  rw [radial_maxwell_iff h hc hs]
  exact (maxwell_congr EventuallyEq.rfl (read_back hc.polar (pull_skew h hs)).symm _).trans
    (Profile.optical_in_chart hc hn _ _ _)

end SeedCore.V5.B4Metric

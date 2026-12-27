import SeedCore.V5.EYMH.B4MetricMedium
import SeedCore.V5.EYMH.B4MetricFlat

/-!
Static spherical reduction.  R(q) is the area radius, B(q) multiplies dq².
The source J is a contravariant coordinate current.  Its flat counterpart
is determined by the two coordinate volumes, not carried over unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric
open Filter
open scoped Topology

structure Profile where
  A : ℝ → ℝ
  B : ℝ → ℝ
  R : ℝ → ℝ

def Profile.metricField (p : Profile) : Tensor :=
  fun x => metric (p.A (x 1)) (p.B (x 1)) (p.R (x 1)) (sine x)

def Profile.index (p : Profile) (q : ℝ) : Medium := optics (p.A q) (p.B q) (p.R q) q

def Profile.Good (p : Profile) (q : ℝ) : Prop :=
  0 < q ∧ 0 < p.A q ∧ 0 < p.B q ∧ 0 < p.R q

def Profile.Chart (p : Profile) (x : Point) : Prop :=
  0 < sine x ∧ ∀ᶠ q in 𝓝 (x 1), p.Good q

theorem Profile.chart_of_continuous {p : Profile} {x : Point}
    (hs : 0 < sine x) (h : p.Good (x 1)) (ha : ContinuousAt p.A (x 1))
    (hb : ContinuousAt p.B (x 1)) (hr : ContinuousAt p.R (x 1)) : p.Chart x :=
  ⟨hs, (lt_mem_nhds h.1).and ((continuousAt_const.eventually_lt ha h.2.1).and
    ((continuousAt_const.eventually_lt hb h.2.2.1).and
      (continuousAt_const.eventually_lt hr h.2.2.2)))⟩

theorem Profile.Chart.polar {p : Profile} {x : Point} (hx : p.Chart x) : Polar x :=
  ⟨hx.2.self_of_nhds.1, hx.1⟩

/-- Spherical flat sources as charge and orthonormal current components. -/
def Profile.flatSource (p : Profile) (J : Current) (x : Point) : Ix → ℝ :=
  let q := x 1
  let w := Real.sqrt (p.A q) * Real.sqrt (p.B q) * p.R q ^ 2 / q ^ 2
  ![w * J x 0, w * J x 1, w * q * J x 2, w * q * sine x * J x 3]

theorem Profile.source_eq {p : Profile} {x : Point} (hx : p.Chart x) (J : Current) :
    undensify x (sourceDensity p.metricField J x) = p.flatSource J x := by
  obtain ⟨hq, ha, hb, _⟩ := hx.2.self_of_nhds
  have hs := hx.1
  rw [four_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [undensify, sourceDensity, Profile.metricField, Profile.flatSource, metric_volume ha hb hs] <;>
    field_simp

@[simp] theorem Profile.flatSource_zero (p : Profile) (x : Point) : p.flatSource 0 x = 0 := by
  rw [four_eq_iff]
  simp [Profile.flatSource]

def displacement (n : ℝ → Medium) (E : Field) : Field := fun y => (n (y 1)).act (E y)
def intensity (n : ℝ → Medium) (M : Field) : Field := fun y => (n (y 1)).invAct (M y)

def OpticalAt (n : ℝ → Medium) (E M : Field) (S : Ix → ℝ) (x : Point) : Prop :=
  FlatAt E M (displacement n E) (intensity n M) S x

theorem Profile.density_near {p : Profile} {x : Point} (hx : p.Chart x) (E M : Field) :
    raised p.metricField (fieldTensor E M) =ᶠ[𝓝 x]
      dualTensor (displacement p.index E) (intensity p.index M) := by
  filter_upwards [hx.polar.near, (radius_tendsto x).eventually hx.2]
    with y hy hg
  exact density_frame hg.2.1 hg.2.2.1 hg.2.2.2 hg.1 hy.2 (E y) (M y)

theorem Profile.optical_in_chart {p : Profile} {x : Point} (hx : p.Chart x)
    {n : ℝ → Medium} (hn : p.index =ᶠ[𝓝 (x 1)] n) (E M : Field) (J : Current) :
    MaxwellAt p.metricField (fieldTensor E M) J x ↔ OpticalAt n E M (p.flatSource J x) x := by
  have he : raised p.metricField (fieldTensor E M) =ᶠ[𝓝 x]
      dualTensor (displacement n E) (intensity n M) := by
    refine (Profile.density_near hx E M).trans ?_
    filter_upwards [(radius_tendsto x).eventually hn] with y hy
    simp only [dualTensor, displacement, intensity, hy]
  unfold OpticalAt
  rw [flat_of_local_density hx.polar he, Profile.source_eq hx]

/-- Full classical PDE equivalence, in both directions, for arbitrary E and B. -/
theorem metric_maxwell_iff {p : Profile} {x : Point} (hx : p.Chart x)
    (E M : Field) (J : Current) :
    MaxwellAt p.metricField (fieldTensor E M) J x ↔
      OpticalAt p.index E M (p.flatSource J x) x :=
  Profile.optical_in_chart hx EventuallyEq.rfl E M J

/-- Every local two-form is covered, including fields without any spatial symmetry. -/
theorem tensor_maxwell_iff {p : Profile} {x : Point} (hx : p.Chart x)
    {F : Tensor} (hf : ∀ᶠ y in 𝓝 x, Skew (F y)) (J : Current) :
    MaxwellAt p.metricField F J x ↔ OpticalAt p.index (readE F) (readB F) (p.flatSource J x) x :=
  (maxwell_congr EventuallyEq.rfl (read_back hx.polar hf).symm J).trans
    (metric_maxwell_iff hx _ _ J)

def areal (A B : ℝ → ℝ) : Profile := ⟨A, B, id⟩

def arealIndex (A B : ℝ → ℝ) (r : ℝ) : Medium :=
  ⟨1 / (Real.sqrt (A r) * Real.sqrt (B r)), Real.sqrt (B r) / Real.sqrt (A r)⟩

theorem areal_index_eq (A B : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (areal A B).index r = arealIndex A B r := by
  refine Medium.ext ?_ rfl
  change r ^ 2 / (r ^ 2 * Real.sqrt (A r) * Real.sqrt (B r)) =
    1 / (Real.sqrt (A r) * Real.sqrt (B r))
  rw [mul_assoc]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ)
    (Real.sqrt (A r) * Real.sqrt (B r)) (pow_ne_zero 2 hr.ne')

theorem areal_chart {A B : ℝ → ℝ} {x : Point} (hx : Polar x)
    (ha : 0 < A (x 1)) (hb : 0 < B (x 1)) (hca : ContinuousAt A (x 1))
    (hcb : ContinuousAt B (x 1)) : (areal A B).Chart x :=
  Profile.chart_of_continuous hx.2 ⟨hx.1, ha, hb, hx.1⟩ hca hcb continuousAt_id

/-- The diagonal input (-A,B,r²,r²sin²θ) gives a matched radial/tangential
medium, with no symmetry assumption on the electromagnetic field. -/
theorem areal_maxwell_iff {A B : ℝ → ℝ} {x : Point} (hx : Polar x)
    (ha : 0 < A (x 1)) (hb : 0 < B (x 1)) (hca : ContinuousAt A (x 1))
    (hcb : ContinuousAt B (x 1)) {F : Tensor} (hf : ∀ᶠ y in 𝓝 x, Skew (F y)) (J : Current) :
    MaxwellAt (areal A B).metricField F J x ↔
      OpticalAt (arealIndex A B) (readE F) (readB F) ((areal A B).flatSource J x) x := by
  have he : (areal A B).index =ᶠ[𝓝 (x 1)] arealIndex A B := by
    filter_upwards [lt_mem_nhds hx.1] with r hr using areal_index_eq A B hr
  exact (maxwell_congr EventuallyEq.rfl (read_back hx hf).symm J).trans
    (Profile.optical_in_chart (areal_chart hx ha hb hca hcb) he _ _ J)

/-- Solution sets agree on an arbitrary open part of the areal chart.
Antisymmetry is only required inside that part. -/
theorem areal_region_iff {A B : ℝ → ℝ} {U : Set Point} (hu : IsOpen U)
    (hp : ∀ x ∈ U, Polar x ∧ 0 < A (x 1) ∧ 0 < B (x 1) ∧
      ContinuousAt A (x 1) ∧ ContinuousAt B (x 1))
    {F : Tensor} (hf : ∀ x ∈ U, Skew (F x)) (J : Current) :
    (∀ x ∈ U, MaxwellAt (areal A B).metricField F J x) ↔
    (∀ x ∈ U, OpticalAt (arealIndex A B) (readE F) (readB F)
      ((areal A B).flatSource J x) x) := by
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  obtain ⟨hx', ha, hb, hca, hcb⟩ := hp x hx
  have hn : ∀ᶠ y in 𝓝 x, y ∈ U := hu.mem_nhds hx
  exact areal_maxwell_iff hx' ha hb hca hcb (hn.mono hf) J

end SeedCore.V5.B4Metric

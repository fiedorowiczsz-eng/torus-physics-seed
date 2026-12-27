import SeedCore.V5.EYMH.B4StaticTest
import SeedCore.V5.EYMH.B4StaticScalar

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Curvature

open SeedCore.V5.B4Birk SeedCore.V5.B4EY
open B4Birk.Axis Set Filter Topology

variable {a b : ℝ} {f : Fields} {x y : ℝ → ℝ}

theorem ingoing (h : MetricData a b f) : Slicing a b f (radialA f) (fun _ => 0) :=
  ⟨on_open h.reg.lapse_c1 h.lapse₂,contDiffOn_const,fun _ _ => by simp⟩

theorem diagonal (ha : 0 < a) (h : MetricData a b f) (hn : ∀ r ∈ Ioo a b, radialN f r ≠ 0) :
    Slicing a b f (fun _ => 0) (fun r => (radialN f r)⁻¹) := by
  refine ⟨contDiffOn_const,(on_open (h.reg.metric_c1 ha) h.metric₂).inv hn,?_⟩
  intro r hr
  simp [timeFactor,hn r hr]

/-- Angular mass has already been divided by 4π, and the time interval
has unit coordinate length. The scalar uses the coordinate Ricci tensor. -/
def geometricAction (αG lam a b : ℝ) (f : Fields) (x y : ℝ → ℝ) : ℝ :=
  ∫ r in a..b, Real.sqrt ((frame f x y).D (0,r)) *
    (r^2 * scalarAt (frame f x y) ((0,r),(Real.pi/2,0)) / 4 - αG * energy lam r (jet f r))

theorem reduction (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (h : MetricData a b f)
    (s : Slicing a b f x y) :
    geometricAction αG lam a b f x y = action αG lam a b f -
      (metricBoundary f b - metricBoundary f a) / 4 := by
  rw [← curvature_action_reduction αG lam ha hab h,geometricAction,curvatureAction]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro r hr
  have hd : (frame f x y).D (0,r) = radialA f r ^ 2 := s.det r hr
  dsimp only
  rw [hd,Real.sqrt_sq (radialA_pos f r).le,
    scalar_from_ricci ha h s ((0,r),(Real.pi/2,0)) hr (by simp)]

/-- Vary the metric with the profiles, using a regular chart throughout. -/
def variational (αG lam a b : ℝ) (f : Fields) : Prop :=
  ∀ v, (∀ i, Test a b (v i)) →
    HasDerivAt (fun t => geometricAction αG lam a b (vary f v t)
      (radialA (vary f v t)) (fun _ => 0)) 0 0

theorem first_variation_iff (αG lam : ℝ) (ha : 0 < a) (hab : a ≤ b) (hf : Geometry a b f) :
    variational αG lam a b f ↔ CompactStationary αG lam a b f := by
  unfold variational CompactStationary
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  let c := (metricBoundary f b - metricBoundary f a) / 4
  have he (t : ℝ) : geometricAction αG lam a b (vary f v t)
      (radialA (vary f v t)) (fun _ => 0) = action αG lam a b (vary f v t) - c := by
    have hm := (hf.variation hv t).metric ha
    rw [reduction αG lam ha hab hm (ingoing hm),
      fixed_boundary hv (show b ∉ Ioo a b from fun h => (lt_irrefl _) h.2),
      fixed_boundary hv (show a ∉ Ioo a b from fun h => (lt_irrefl _) h.1)]
  simp_rw [he]
  constructor
  · intro h
    simpa using! h.add_const c
  · exact fun h => h.sub_const c

theorem tensor_BFM {αG : ℝ} (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Geometry a b f) :
    variational αG lam a b f ↔ ∀ r ∈ Ioo a b, BFMAt αG lam f r := by
  rw [first_variation_iff αG lam ha hab.le hf,compact_iff_stationary_c1 αG lam ha hab hf.regular,
    stationary_iff_bfm hα lam ha hab hf.regular]

end SeedCore.V5.B4Curvature

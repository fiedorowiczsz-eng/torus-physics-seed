import SeedCore.V5.EYMH.B4EYMain
import SeedCore.V5.EYMH.B4StaticJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Curvature

open SeedCore.V5.B4Birk SeedCore.V5.B4EY
open B4Birk.Axis Set Filter Topology

open B4EY.Coord
variable {a b : ℝ} {f v : Fields}

/-- Local regularity of the geometry on the integration interval. No
smoothness of the matter fields beyond that in the variational problem. -/
structure Geometry (a b : ℝ) (f : Fields) : Prop where
  regular : Regular a b f
  mu : ∀ r ∈ Icc a b, ContDiffAt ℝ 2 (f mass) r
  delta : ∀ r ∈ Icc a b, ContDiffAt ℝ 2 (f logA) r

theorem c1_of_second {g : ℝ → ℝ} (h : ∀ r ∈ Icc a b, ContDiffAt ℝ 2 g r) :
    C1 a b (deriv g) := by
  have hd (r) (hr : r ∈ Icc a b) : ContDiffAt ℝ 1 (deriv g) r :=
    (h r hr).derivWithin (by norm_num)
  exact ⟨fun r hr => (hd r hr).differentiableAt (by simp),fun r hr =>
    ((hd r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt⟩

theorem Geometry.metric (hf : Geometry a b f) (ha : 0 < a) : MetricData a b f := by
  refine ⟨hf.regular,c1_of_second (fun r hr => (hf.delta r hr).exp),c1_of_second ?_⟩
  intro r hr
  have hn := radial_ne ha hr
  have hd := hf.mu r hr
  unfold radialN metricN
  fun_prop (disch := assumption)

theorem Geometry.variation (hf : Geometry a b f) (hv : ∀ i, Test a b (v i)) (t : ℝ) :
    Geometry a b (vary f v t) := by
  refine ⟨fun i => (hf.regular i).add ((C1.const a b t).mul (hv i).c1),?_,?_⟩
  · intro r hr
    exact (hf.mu r hr).add (contDiffAt_const.mul (((hv mass).1.of_le (by simp)).contDiffAt))
  · intro r hr
    exact (hf.delta r hr).add (contDiffAt_const.mul (((hv logA).1.of_le (by simp)).contDiffAt))

theorem fixed_boundary (hv : ∀ i, Test a b (v i)) {r : ℝ} (hr : r ∉ Ioo a b)
    (f : Fields) (t : ℝ) : metricBoundary (vary f v t) r = metricBoundary f r := by
  have hz (i : Coord) : vary f v t i =ᶠ[𝓝 r] f i := by
    have hn : r ∉ tsupport (v i) := fun h => hr ((hv i).2 h)
    filter_upwards [(isClosed_tsupport (v i)).isOpen_compl.mem_nhds hn] with y hy
    have he : v i y = 0 := by
      by_contra hc
      exact hy (subset_closure (show y ∈ Function.support (v i) from hc))
    simp [vary,he]
  have hA : radialA (vary f v t) =ᶠ[𝓝 r] radialA f :=
    (hz logA).mono fun _ he => congrArg Real.exp he
  have hN : radialN (vary f v t) =ᶠ[𝓝 r] radialN f :=
    (hz mass).mono fun x he => congrArg (metricN x) he
  rw [metricBoundary,metricBoundary,hA.deriv_eq,hN.deriv_eq,hA.eq_of_nhds,hN.eq_of_nhds]

end SeedCore.V5.B4Curvature

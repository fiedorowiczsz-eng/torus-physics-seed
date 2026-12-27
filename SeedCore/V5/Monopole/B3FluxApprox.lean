import SeedCore.V5.Monopole.B3FluxBase
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Przybliżanie prądów klasy C¹ w zamkniętej kuli

Pochodna przybliżenia jest splotem z pochodną pola. Granica jest wspólna
w parametrze przybliżenia i w zmiennej przestrzennej. Na zbiorze zwartym
daje to zbieżność jednostajną i przejście do granicy pod całką.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux.Approx

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection
open Filter Topology MeasureTheory ContinuousLinearMap
open scoped Convolution

def kernel (k : ℕ) : ContDiffBump (0 : Space) :=
  ⟨(1 / ((k : ℝ) + 1)) / 2, 1 / ((k : ℝ) + 1), by positivity,
    half_lt_self (by positivity)⟩

theorem kernel_small : Tendsto (fun k => (kernel k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Splot ze znormalizowanym jądrem o promieniu 1/(k+1). -/
def smooth (k : ℕ) (f : Space → Space) : Space → Space :=
  (kernel k).normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem smooth_contDiff {f : Space → Space} (hf : Continuous f) (k : ℕ) :
    ContDiff ℝ 2 (smooth k f) :=
  (kernel k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (kernel k).contDiff_normed hf.locallyIntegrable

theorem smooth_axis {f : Space → Space} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i : Fin 3) (k : ℕ) :
    axisDeriv i (smooth k f) = smooth k (axisDeriv i f) := by
  funext x
  have hh : LocallyIntegrable ((kernel k).normed volume) volume :=
    (kernel k).continuous_normed.locallyIntegrable
  have hd := hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hh hf x
  rw [axisDeriv, smooth, hd.fderiv, convolution_precompR_apply (lsmul ℝ ℝ) hh
    (hc.fderiv ℝ) (hf.continuous_fderiv one_ne_zero)]
  rfl

variable {α : Type*} {l : Filter α} {k : α → ℕ} {u : α → Space} {x : Space}

theorem smooth_tendsto {f : Space → Space} (hf : Continuous f)
    (hk : Tendsto k l atTop) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun a => smooth (k a) f (u a)) l (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right (μ := volume) (φ := fun a => kernel (k a))
    (g := fun _ => f) (kernel_small.comp hk)
    (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
    ((hf.tendsto x).comp tendsto_snd) hu

theorem smooth_axis_tendsto {f : Space → Space} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (i : Fin 3)
    (hk : Tendsto k l atTop) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun a => axisDeriv i (smooth (k a) f) (u a)) l (𝓝 (axisDeriv i f x)) := by
  simp only [smooth_axis hf hc]
  exact smooth_tendsto ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) hk hu

/-- Wspólny argument dla miary na sferze i miary ograniczonej do otwartej kuli. -/
theorem integral_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hm : ∀ᵐ x ∂μ, x ∈ K) {F : ℕ → X → ℝ} {f : X → ℝ}
    (hF : ∀ n : ℕ, Continuous (F n)) (hf : Continuous f)
    (ht : ∀ x : X, Tendsto (fun a : ℕ × X => F a.1 a.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hl : TendstoLocallyUniformly F f atTop := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_
    exact (((hf.tendsto x).comp tendsto_snd).prodMk_nhds (ht x)).mono_right
      (nhds_le_uniformity _)
  have hu : TendstoUniformlyOn F f atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      (hl.tendstoLocallyUniformlyOn)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show C < C + 1 by linarith) hC
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1)
    (Eventually.of_forall fun n => (hF n).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · exact hb.mono fun _ hn => hm.mono fun x hx => hn x hx
  · exact hm.mono fun _ hx => hu.tendsto_at hx

end SeedCore.V5.B3Flux.Approx

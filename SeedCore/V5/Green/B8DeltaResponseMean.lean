import SeedCore.V5.Green.B8DeltaTwoGridOperator
import Mathlib.MeasureTheory.Integral.Prod

/-!
For a volume L² kernel the mean of the periodic response is determined
by the two zero modes. This holds for arbitrary classes. In particular
there is no continuity requirement on either input of the pairing.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open scoped BoundedContinuousFunction

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {g : R3 → ℝ}

theorem periodResponse_integral_L2 (hL : 0 < L)
    (hg : MemLp g 2 (volume.restrict (periodCell L))) (u : periodL2 L) (x : R3) :
    periodResponse hL (periodPair hg) u x =
      ∫ y in periodCell L, g y * u (periodMove L y x) := by
  have he := (periodResponse_integral hL hg (Lp.memLp u) x).2
  rw [Lp.toLp_coeFn] at he
  simpa only [periodMove, add_comm x] using he

theorem shifted_product_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {F G : α → ℝ} {w : α → α → α} (hi : Integrable F μ) (hj : Integrable G μ)
    (hm : Measurable (fun p : α × α ↦ F (w p.2 p.1)))
    (hw : ∀ y, MeasurePreserving (w y) μ μ)
    (hn : ∀ y, (∫ x, ‖F (w y x)‖ ∂μ) = ∫ x, ‖F x‖ ∂μ) :
    Integrable (Function.uncurry (fun x y ↦ G y * F (w y x))) (μ.prod μ) := by
  have hk : AEStronglyMeasurable (fun p : α × α ↦ G p.2) (μ.prod μ) :=
    hj.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have ha : AEStronglyMeasurable (Function.uncurry (fun x y ↦ G y * F (w y x))) (μ.prod μ) :=
    hk.mul hm.aestronglyMeasurable
  refine (integrable_prod_iff' ha).mpr ⟨?_, ?_⟩
  · filter_upwards with y
    exact ((hw y).integrable_comp_of_integrable hi).const_mul (G y)
  · refine (hj.norm.mul_const (∫ x, ‖F x‖ ∂μ)).congr ?_
    filter_upwards with y
    change ‖G y‖ * (∫ x, ‖F x‖ ∂μ) = ∫ x, ‖G y * F (w y x)‖ ∂μ
    simp only [norm_mul, integral_const_mul, hn]

theorem periodResponse_product_integrable (hL : 0 < L) {f : R3 → ℝ}
    (hi : IntegrableOn f (periodCell L) volume) (hm : Measurable f)
    (hj : IntegrableOn g (periodCell L) volume) :
    Integrable (Function.uncurry (fun x y ↦ g y * f (periodMove L y x)))
      ((volume.restrict (periodCell L)).prod (volume.restrict (periodCell L))) := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  refine shifted_product_integrable (w := periodMove L) hi hj ?_ (periodMove_preserving hL) ?_
  · have hs : Measurable (fun p : R3 × R3 ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    exact hm.comp ((wrap_measurable L).comp hs)
  · intro y
    exact integral_periodMove hL y (f := fun z ↦ ‖f z‖) hi.norm

theorem periodResponse_mass (hL : 0 < L)
    (hg : MemLp g 2 (volume.restrict (periodCell L))) (u : periodL2 L) :
    (∫ x in periodCell L, periodResponse hL (periodPair hg) u x) =
      (∫ y in periodCell L, g y) * ∫ x in periodCell L, u x := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hi := (Lp.memLp u).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  simp_rw [periodResponse_integral_L2 hL hg u]
  have hj := hg.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  rw [integral_integral_swap (periodResponse_product_integrable hL hi
    (Lp.stronglyMeasurable u).measurable hj)]
  simp_rw [integral_const_mul, fun y ↦ integral_periodMove hL y hi, integral_mul_const]

theorem periodResponse_constant (hL : 0 < L)
    (hg : MemLp g 2 (volume.restrict (periodCell L))) (c : ℝ)
    (hc : MemLp (fun _ : R3 ↦ c) 2 (volume.restrict (periodCell L))) (x : R3) :
    periodResponse hL (periodPair hg) (hc.toLp (fun _ ↦ c)) x =
      (∫ y in periodCell L, g y) * c := by
  rw [(periodResponse_integral hL hg hc x).2, integral_mul_const]

end SeedCore.V5.B8Delta

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.ProjIcc

/-!
Scalar differentiation on a compact strip, and two chain rules used in Fermat's
principle. No bound on a derivative of the medium is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


/-- Joint continuity of the integrand and its parameter derivative on a strip
gives a single dominating constant by compactness. -/
theorem firstVariationOnStrip {a b : ℝ} (hab : a ≤ b) {F D : ℝ → ℝ → ℝ}
    (h : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ t ∈ Icc a b,
      ContinuousAt (Function.uncurry F) (u, t) ∧
      ContinuousAt (Function.uncurry D) (u, t) ∧
      HasDerivAt (fun e => F e t) (D u t) u) :
    HasDerivAt (fun e => ∫ t in a..b, F e t) (∫ t in a..b, D 0 t) 0 := by
  obtain ⟨r, hr, hstrip⟩ := nhds_basis_closedBall.eventually_iff.mp h
  have hc : ContinuousOn (Function.uncurry D) (closedBall 0 r ×ˢ Icc a b) :=
    fun p hp => (hstrip hp.1 p.2 hp.2).2.1.continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) r).prod isCompact_Icc
    ).exists_bound_of_continuousOn hc
  have hf (u : ℝ) (hu : u ∈ closedBall 0 r) : ContinuousOn (F u) (Icc a b) := by
    intro t ht
    exact ((hstrip hu t ht).1.comp (f := fun s => (u, s))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hd : ContinuousOn (D 0) (Icc a b) := by
    intro t ht
    exact ((hstrip (mem_closedBall_self hr.le) t ht).2.1.comp
      (f := fun s => ((0 : ℝ), s))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hsub : Ι a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (bound := fun _ => C) (closedBall_mem_nhds 0 hr) ?_
    ((hf 0 (mem_closedBall_self hr.le)).intervalIntegrable_of_Icc hab)
    ((hd.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [closedBall_mem_nhds (0 : ℝ) hr] with u hu
    exact ((hf u hu).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact ae_of_all _ fun t ht u hu => hC (u, t) ⟨hu, hsub ht⟩
  · exact ae_of_all _ fun t ht u hu => (hstrip hu t (hsub ht)).2.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Differential of the norm at a nonzero vector along an arbitrary curve. -/
theorem norm_hasDerivAt {x : ℝ → E} {t : ℝ} {v : E} (hx : HasDerivAt x v t)
    (hne : x t ≠ 0) :
    HasDerivAt (fun s => ‖x s‖) (⟪x t, v⟫ / ‖x t‖) t := by
  have hd := hx.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  refine hd.congr_deriv ?_
  rw [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

variable [CompleteSpace E]

theorem index_hasDerivAt {n : E → ℝ} {x : ℝ → E} {t : ℝ} {v : E}
    (hn : DifferentiableAt ℝ n (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => n (x s)) ⟪∇ n (x t), v⟫ t := by
  rw [inner_gradient_left]
  exact hn.hasFDerivAt.comp_hasDerivAt t hx

theorem gradient_continuousAt {n : E → ℝ} {x : E} (hn : ContDiffAt ℝ 1 n x) :
    ContinuousAt (∇ n) x :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
    (hn.continuousAt_fderiv one_ne_zero)

end SeedCore.V5.B5Ray

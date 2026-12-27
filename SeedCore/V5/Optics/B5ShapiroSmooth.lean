import SeedCore.V5.Optics.B5ShapiroSymbol
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
Regularność i rachunek fazy potrzebne do różniczkowania czasu grupowego
skończonego stosu. Gładkość dotyczy wejściowych wag ośrodka.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Filter Topology ComplexConjugate
open SeedCore.L5_SUNConfinementAndOpticalMetric

set_option maxHeartbeats 1200000 in
/-- Przestawienie pochodnej po parametrze i pochodnej po częstości. -/
theorem swap_derivatives {F : ℝ × ℝ → ℝ} {x y D : ℝ}
    (h : ContDiffAt ℝ 2 F (x, y))
    (hD : HasDerivAt (fun a => deriv (fun b => F (a, b)) y) D x) :
    HasDerivAt (fun b => deriv (fun a => F (a, b)) x) D y := by
  have ha (a b : ℝ) : HasDerivAt (fun z : ℝ => (z, b)) (1, 0) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a b)
  have hb (a b : ℝ) : HasDerivAt (fun z : ℝ => (a, z)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id' b)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hxy : HasDerivAt (fun a => deriv (fun b => F (a, b)) y)
      (fderiv ℝ (fderiv ℝ F) (x, y) (1, 0) (0, 1)) x := by
    have hu := (hd.hasFDerivAt.comp_hasDerivAt (f := fun z => (z, y)) x (ha x y)).clm_apply
      (hasDerivAt_const x ((0, 1) : ℝ × ℝ))
    simp only [map_zero, add_zero] at hu
    refine hu.congr_of_eventuallyEq ?_
    filter_upwards [(ha x y).continuousAt.eventually (h.eventually (by simp))] with a hf
    exact ((hf.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun z => (a, z)) y (hb a y)).deriv
  have hyx : HasDerivAt (fun b => deriv (fun a => F (a, b)) x)
      (fderiv ℝ (fderiv ℝ F) (x, y) (0, 1) (1, 0)) y := by
    have hv := (hd.hasFDerivAt.comp_hasDerivAt (f := fun z => (x, z)) y (hb x y)).clm_apply
      (hasDerivAt_const y ((1, 0) : ℝ × ℝ))
    simp only [map_zero, add_zero] at hv
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [(hb x y).continuousAt.eventually (h.eventually (by simp))] with b hf
    exact ((hf.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt (f := fun z => (z, b)) x (ha x b)).deriv
  exact hyx.congr_deriv ((h.isSymmSndFDerivAt (by simp) _ _).trans (hxy.unique hD))

theorem conj_derivative {f : ℝ → ℂ} {a : ℂ} {x : ℝ} (hf : HasDerivAt f a x) :
    HasDerivAt (fun t => conj (f t)) (conj a) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf

theorem arg_derivative_at_one {f : ℝ → ℂ} {v : ℝ} (hf : f 0 = 1)
    (hd : HasDerivAt f (Complex.I * (v : ℂ)) 0) :
    HasDerivAt (fun t => Complex.arg (f t)) v 0 := by
  have hlog := hd.clog_real (by rw [hf]; exact Complex.one_mem_slitPlane)
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hlog
  simpa [Function.comp_def, Complex.log_im, hf] using hi

theorem arg_smooth_at_one {f : ℝ × ℝ → ℂ} {z : ℝ × ℝ}
    (hf : f z = 1) (hs : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 2 (fun p => Complex.arg (f p)) z := by
  have hl : ContDiffAt ℂ 2 Complex.log (f z) :=
    Complex.contDiffAt_log (by rw [hf]; exact Complex.one_mem_slitPlane)
  have h := Complex.imCLM.contDiff.contDiffAt.comp z ((hl.restrict_scalars ℝ).comp z hs)
  simpa [Function.comp_def, Complex.log_im] using h

/-- Wagi pojedynczej komórki jako funkcje siły zaburzenia.
W punkcie odniesienia obie mają wartość próżniową. -/
structure Layer where
  electric : ℝ → ℝ
  magnetic : ℝ → ℝ
  e0 : electric 0 = 1
  p0 : magnetic 0 = 1
  smoothE : ContDiffAt ℝ 2 electric 0
  smoothP : ContDiffAt ℝ 2 magnetic 0

def Layer.weight (c : Layer) : ℝ := (deriv c.electric 0 + deriv c.magnetic 0) / 2

def weights (L : List Layer) (t : ℝ) : List (ℝ × ℝ) :=
  L.map (fun c => (c.electric t, c.magnetic t))

def contrast (L : List Layer) : ℝ := (L.map Layer.weight).sum

theorem weights_zero (L : List Layer) : weights L 0 = List.replicate L.length (1, 1) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, ← ih]
    simp [weights, c.e0, c.p0]

theorem contrast_cons (c : Layer) (L : List Layer) :
    contrast (c :: L) = c.weight + contrast L := by simp [contrast]

/-- Pełna, nieliniowa waga SEED dla potencjału `t * Φ`. -/
def metricIndex (γ Φ t : ℝ) : ℝ := opticalIndex γ (t * Φ)

theorem metricIndex_zero (γ Φ : ℝ) : metricIndex γ Φ 0 = 1 := by
  simp [metricIndex, opticalIndex]

theorem metricIndex_derivative (γ Φ : ℝ) :
    HasDerivAt (metricIndex γ Φ) (-(1 + γ) * Φ) 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).mul_const Φ
  have ha := (h.const_mul (2 * γ)).const_sub 1
  have hb := (h.const_mul 2).const_add 1
  refine ((ha.div hb (by norm_num)).sqrt (by norm_num)).congr_deriv ?_
  norm_num
  ring

theorem metricIndex_smooth (γ Φ : ℝ) : ContDiffAt ℝ 2 (metricIndex γ Φ) 0 := by
  unfold metricIndex opticalIndex
  apply ContDiffAt.sqrt
  · apply ContDiffAt.div
    · fun_prop
    · fun_prop
    · norm_num
  · norm_num

def metricLayer (γ Φ : ℝ) : Layer where
  electric := metricIndex γ Φ
  magnetic := metricIndex γ Φ
  e0 := metricIndex_zero γ Φ
  p0 := metricIndex_zero γ Φ
  smoothE := metricIndex_smooth γ Φ
  smoothP := metricIndex_smooth γ Φ

theorem metric_contrast (γ : ℝ) (Φ : List ℝ) :
    contrast (Φ.map (metricLayer γ)) = -(1 + γ) * Φ.sum := by
  induction Φ with
  | nil => simp [contrast]
  | cons a Φ ih =>
    rw [List.map_cons, contrast_cons, ih, Layer.weight, List.sum_cons]
    dsimp only [metricLayer]
    rw [(metricIndex_derivative γ a).deriv]
    ring

end SeedCore.V5.B5Shapiro

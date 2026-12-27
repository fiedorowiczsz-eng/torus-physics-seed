import SeedCore.V5.Fock.B6FockGeometry
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# B6.3. Jakobian trójwymiarowy

Lokalną skalę różniczki otrzymujemy z granicy ilorazów różnicowych
w dowolnym kierunku. Wymiar docelowy jest większy od źródłowego,
więc obliczamy normę wyznacznika i wyznacznik macierzy Grama.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric WithLp Filter MeasureTheory
open scoped Topology
open SeedCore.L5_FockSphereAndMadelungBounds

theorem norm_fderiv_sq_of_secant {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {x : X} (hf : DifferentiableAt ℝ f x) (v : X)
    (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ t : ℝ, ‖f (x + t • v) - f x‖ ^ 2 = t ^ 2 * g t) :
    ‖fderiv ℝ f x v‖ ^ 2 = g 0 := by
  refine tendsto_nhds_unique
    ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm.pow 2) ?_
  refine (hg.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [norm_smul, mul_pow, h t, Real.norm_eq_abs, sq_abs]
  field_simp

theorem differentiable_D (a : ℝ) : Differentiable ℝ (D a) := by
  unfold D fockDenom momentumSq triple
  fun_prop

theorem continuous_D (a : ℝ) : Continuous (D a) := (differentiable_D a).continuous

variable {a : ℝ} (ha : 0 < a)
include ha

theorem continuous_scale : Continuous (scale a) :=
  continuous_const.div (continuous_D a) (fun p => (D_pos ha p).ne')

theorem continuous_J : Continuous (J a) := (continuous_scale ha).pow _

theorem differentiable_forward : Differentiable ℝ (forward a) := by
  rw [differentiable_piLp]
  intro i
  have hdiv : ∀ f : P → ℝ, Differentiable ℝ f →
      Differentiable ℝ (fun p => f p / D a p) :=
    by
      intro f hf
      simp only [div_eq_mul_inv]
      exact hf.mul ((differentiable_D a).inv (fun p => (D_pos ha p).ne'))
  fin_cases i
  · exact hdiv (fun p => 2 * a * p 0) (by fun_prop)
  · exact hdiv (fun p => 2 * a * p 1) (by fun_prop)
  · exact hdiv (fun p => 2 * a * p 2) (by fun_prop)
  · exact hdiv (fun p => a ^ 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) (by fun_prop)

theorem continuous_chart : Continuous (chart ha) :=
  (differentiable_forward ha).continuous.subtype_mk _

theorem chart_embedding : MeasurableEmbedding (chart ha) :=
  (continuous_chart ha).measurableEmbedding (chart_injective ha)

theorem norm_fderiv_forward (p v : P) :
    ‖fderiv ℝ (forward a) p v‖ = scale a p * ‖v‖ := by
  have hc : Continuous (fun t : ℝ => scale a (p + t • v)) :=
    (continuous_scale ha).comp (by fun_prop)
  have h := norm_fderiv_sq_of_secant (differentiable_forward ha p) v
    (fun t => scale a (p + t • v) * scale a p * ‖v‖ ^ 2)
    ((hc.mul continuous_const).mul continuous_const) (by
      intro t
      rw [chord_factor ha, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring)
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (scale_pos ha p).le (norm_nonneg _))]
  simpa only [zero_smul, add_zero, mul_pow, ← sq] using h

/-- Rzeczywista różniczka jest dodatnią wielokrotnością izometrii liniowej. -/
theorem derivative_isometry (p : P) :
    ∃ U : P →ₗᵢ[ℝ] V, (fderiv ℝ (forward a) p).toLinearMap = scale a p • U.toLinearMap := by
  let L := (fderiv ℝ (forward a) p).toLinearMap
  have hs := scale_pos ha p
  let U : P →ₗᵢ[ℝ] V :=
    { toLinearMap := (scale a p)⁻¹ • L
      norm_map' := by
        intro v
        change ‖(scale a p)⁻¹ • (fderiv ℝ (forward a) p v)‖ = ‖v‖
        rw [norm_smul, norm_fderiv_forward ha, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
          inv_mul_cancel_left₀ hs.ne'] }
  exact ⟨U, (smul_inv_smul₀ hs.ne' L).symm⟩

theorem forward_jacobian (p : P) :
    (fderiv ℝ (forward a) p).toLinearMap.normDet = J a p := by
  obtain ⟨U, hU⟩ := derivative_isometry ha p
  rw [hU, LinearMap.normDet_smul, LinearIsometry.normDet_eq_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (scale_pos ha p), finrank_euclideanSpace_fin]
  rfl

theorem forward_gram_det (p : P) :
    (Matrix.gram ℝ (fun i => fderiv ℝ (forward a) p (EuclideanSpace.basisFun (Fin 3) ℝ i))).det =
      (2 * a / (a ^ 2 + ‖p‖ ^ 2)) ^ 6 := by
  have h := (fderiv ℝ (forward a) p).toLinearMap.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  rw [forward_jacobian ha, J, scale, D_eq] at h
  rw [← pow_mul] at h
  exact h.symm

end SeedCore.V5.B6Fock

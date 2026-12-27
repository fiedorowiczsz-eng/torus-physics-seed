import SeedCore.V5.Optics.B5ShapiroSmooth
import Mathlib.Analysis.Calculus.MeanValue

/-!
Jednostajne oszacowania w zmiennej częstości. Parametr materiału
przebiega odcinek zwarty. Pochodne wyznaczamy z różniczki zupełnej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Set

def rectangle (K : ℝ) : Set (ℝ × ℝ) := Icc 0 K ×ˢ Icc (-1) 1

def freqD (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ := fderiv ℝ f z (0, 1)

theorem freqD_at {f : ℝ × ℝ → ℂ} {n w : ℝ} (hf : DifferentiableAt ℝ f (n, w)) :
    HasDerivAt (fun u => f (n, u)) (freqD f (n, w)) w := by
  have hp : HasDerivAt (fun u => (n, u)) (0, 1) w :=
    (hasDerivAt_const w n).prodMk (hasDerivAt_id' w)
  exact hf.hasFDerivAt.comp_hasDerivAt (f := fun u => (n, u)) w hp

theorem freqD_smooth {f : ℝ × ℝ → ℂ} {z : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 1 (freqD f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem rectangle_linear (K : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : ∀ z ∈ rectangle K, ContDiffAt ℝ 1 f z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n ∈ Icc 0 K, ∀ w : ℝ, |w| ≤ 1 →
      ‖f (n, w) - f (n, 0)‖ ≤ M * |w| := by
  have hc : ContinuousOn (fderiv ℝ f) (rectangle K) := by
    intro z hz
    exact ((hf z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hrect : IsCompact (rectangle K) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hrect.exists_bound_of_continuousOn hc
  have hconv : Convex ℝ (rectangle K) := (convex_Icc _ _).prod (convex_Icc _ _)
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro n hn w hw
  have hx : (n, (0 : ℝ)) ∈ rectangle K := ⟨hn, by constructor <;> norm_num⟩
  have hy : (n, w) ∈ rectangle K := ⟨hn, abs_le.mp hw⟩
  have hh := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt one_ne_zero)
    (fun z hz => (hC z hz).trans (le_abs_self C)) hx hy
  simpa [Prod.norm_def] using hh

theorem rectangle_quadratic (K : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : ∀ z ∈ rectangle K, ContDiffAt ℝ 2 f z)
    (hz : ∀ n ∈ Icc 0 K, f (n, 0) = 0 ∧ freqD f (n, 0) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n ∈ Icc 0 K, ∀ w : ℝ, |w| ≤ 1 →
      ‖f (n, w)‖ ≤ M * w ^ 2 := by
  obtain ⟨M, hM, hh⟩ := rectangle_linear K (freqD f) (fun z h => freqD_smooth (hf z h))
  refine ⟨M, hM, ?_⟩
  intro n hn w hw
  have hsub (x : ℝ) (hx : x ∈ Icc (-|w|) |w|) : (n, x) ∈ rectangle K :=
    ⟨hn, abs_le.mp ((abs_le.mpr hx).trans hw)⟩
  have hd (x : ℝ) (hx : x ∈ Icc (-|w|) |w|) :=
    freqD_at ((hf _ (hsub x hx)).differentiableAt two_ne_zero)
  have hb (x : ℝ) (hx : x ∈ Icc (-|w|) |w|) :
      ‖deriv (fun u => f (n, u)) x‖ ≤ M * |w| := by
    have hu := hh n hn x ((abs_le.mpr hx).trans hw)
    rw [(hz n hn).2, sub_zero] at hu
    rw [(hd x hx).deriv]
    exact hu.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hM)
  have hx : (0 : ℝ) ∈ Icc (-|w|) |w| := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hy : w ∈ Icc (-|w|) |w| := abs_le.mp le_rfl
  have he := (convex_Icc (-|w|) |w|).norm_image_sub_le_of_norm_deriv_le
    (fun x hx' => (hd x hx').differentiableAt) hb hx hy
  simpa only [(hz n hn).1, sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] using he

end SeedCore.V5.B5Shapiro

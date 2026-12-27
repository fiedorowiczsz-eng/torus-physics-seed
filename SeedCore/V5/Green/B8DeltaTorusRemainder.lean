import SeedCore.V5.Green.B8DeltaLocalSplit
import SeedCore.V5.Green.B8DeltaTorusScale
import SeedCore.V5.Green.B8DeltaTorusParts

/-!
The periodic Green function decomposes into a compact Coulomb singularity
and a C² function. The regular term is produced by the inverse of the
actual periodic shell density, with its additive constant fixed by mass.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter InnerProductSpace Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {x : R3} {φ : R3 → ℝ}

def periodShell (L : ℝ) : R3 → ℝ := shellSource (L / 8) ∘ wrap L

def poleRemainder (L : ℝ) : R3 → ℝ :=
  (fun _ ↦ -periodMean L (localPole (L / 8))) - torusPotential L (periodShell L)

theorem periodShell_periodic (hL : 0 < L) : cubePeriodic L (periodShell L) :=
  fun a y ↦ congrArg (shellSource (L / 8)) (cubePeriodic_wrap hL a y)

theorem shellSource_support (hL : 0 < L) (hx : shellSource (L / 8) x ≠ 0) :
    ∀ a, |x a| ≤ L / 4 := by
  intro a
  have he := PiLp.norm_apply_le x a
  rw [Real.norm_eq_abs] at he
  exact he.trans (le_of_not_gt fun h ↦ hx (shellSource_outer (by positivity) (by linarith)))

theorem periodShell_contDiff (hL : 0 < L) : ContDiff ℝ 2 (periodShell L) :=
  periodize_contDiff (n := 2) hL (by linarith : L / 4 < L / 2)
    (fun _ hx ↦ shellSource_support hL hx) (shellSource_contDiff (by positivity))

theorem periodShell_eq (hL : 0 < L) (hx : x ∈ periodCell L) :
    periodShell L x = shellSource (L / 8) x := by
  apply periodize_eq hL (by linarith : L / 4 < L / 2) (fun _ hy ↦ shellSource_support hL hy)
  intro a
  have he := mem_periodCell.mp hx a
  rw [abs_lt]
  constructor <;> linarith

theorem periodShell_integral (hL : 0 < L) (φ : R3 → ℝ) :
    (∫ y in periodCell L, periodShell L y * φ y) = ∫ y, shellSource (L / 8) y * φ y := by
  calc
    _ = ∫ y in periodCell L, shellSource (L / 8) y * φ y := by
      exact setIntegral_congr_fun (measurableSet_periodCell _) fun y hy ↦
        congrArg (fun z ↦ z * φ y) (periodShell_eq hL hy)
    _ = _ := by
      refine integral_periodCell (by linarith : 3 * L / 8 < L / 2) fun y hy ↦ ?_
      rw [shellSource_outer (by positivity) (by linarith : 2 * (L / 8) < ‖y‖), zero_mul]

theorem periodShell_mean (hL : 0 < L) : periodMean L (periodShell L) = -1 / L ^ 3 := by
  have he := periodShell_integral hL (fun _ ↦ 1)
  simp only [mul_one, integral_shellSource (by positivity : 0 < L / 8)] at he
  rw [periodMean, he]

theorem poleRemainder_contDiff (hL : 0 < L) : ContDiff ℝ 2 (poleRemainder L) :=
  contDiff_const.sub (torusPotential_contDiff hL (n := 2) (by decide)
    (periodShell_contDiff hL))

theorem poleRemainder_periodic (hL : 0 < L) : cubePeriodic L (poleRemainder L) := by
  have hp := torusPotential_periodic hL (periodShell_periodic hL) (periodShell_contDiff hL).continuous
  intro a y
  simp only [poleRemainder, Pi.sub_apply, hp a y]

theorem poleRemainder_laplacian (hL : 0 < L) (x : R3) :
    Δ (poleRemainder L) x = periodShell L x + 1 / L ^ 3 := by
  have hd : ContDiff ℝ 2 (torusPotential L (periodShell L)) :=
    torusPotential_contDiff hL (n := 2) (by decide) (periodShell_contDiff hL)
  have he := congrFun (torusPotential_poisson hL (periodShell_periodic hL)
    (periodShell_contDiff hL)) x
  rw [Pi.neg_apply, periodNormalized, Pi.sub_apply, periodShell_mean hL] at he
  rw [poleRemainder, contDiffAt_const.laplacian_sub hd.contDiffAt]
  simp only [laplacian_const, Pi.zero_apply, zero_sub, he, neg_div, sub_neg_eq_add]

theorem poleRemainder_integral (hL : 0 < L) :
    (∫ y in periodCell L, poleRemainder L y) = -∫ y in periodCell L, localPole (L / 8) y := by
  have he := torusPotential_zero_mean hL (periodShell_periodic hL) (periodShell_contDiff hL)
  rw [periodMean, div_eq_zero_iff] at he
  have hd : ContDiff ℝ 2 (torusPotential L (periodShell L)) :=
    torusPotential_contDiff hL (n := 2) (by decide) (periodShell_contDiff hL)
  have hi : IntegrableOn (fun _ ↦ -periodMean L (localPole (L / 8))) (periodCell L) volume :=
    periodCell_integrable hL continuous_const
  simp only [poleRemainder, Pi.sub_apply]
  rw [integral_sub hi (periodCell_integrable hL hd.continuous),
    he.resolve_right (by positivity), sub_zero, setIntegral_const, measureReal_def,
    volume_periodCell, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le, smul_eq_mul,
    periodMean, mul_neg, mul_div_cancel₀ _ (by positivity)]

theorem poleRemainder_test (hL : 0 < L) (hp : cubePeriodic L φ) (hφ : ContDiff ℝ 2 φ) :
    (∫ y in periodCell L, poleRemainder L y * (-(Δ φ y))) =
      -((∫ y, shellSource (L / 8) y * φ y) + periodMean L φ) := by
  rw [periodic_green_identity hL (poleRemainder_periodic hL) hp (poleRemainder_contDiff hL) hφ]
  have hi : IntegrableOn (fun y ↦ periodShell L y * φ y) (periodCell L) volume :=
    periodCell_integrable hL ((periodShell_contDiff hL).continuous.mul hφ.continuous)
  simp only [poleRemainder_laplacian hL, neg_mul, integral_neg, add_mul]
  rw [integral_add hi ((periodCell_integrable hL hφ.continuous).const_mul _),
    periodShell_integral hL, integral_const_mul, one_div, inv_mul_eq_div, periodMean]

theorem localPole_period_test (hL : 0 < L) (hφ : ContDiff ℝ 2 φ) :
    (∫ y in periodCell L, localPole (L / 8) y * (-(Δ φ y))) =
      φ 0 + ∫ y, shellSource (L / 8) y * φ y := by
  refine Eq.trans ?_ (localPole_test (by positivity : 0 < L / 8) hφ)
  refine integral_periodCell (by linarith : 3 * L / 8 < L / 2) fun y hy ↦ ?_
  rw [localPole_outer (by positivity) (by linarith : 2 * (L / 8) < ‖y‖), zero_mul]

theorem torusGreen_split_ae (hL : 0 < L) :
    localPole (L / 8) + poleRemainder L =ᵐ[volume.restrict (periodCell L)] torusGreen L := by
  have hi : IntegrableOn (localPole (L / 8)) (periodCell L) volume :=
    (localPole_integrable (by positivity)).integrableOn
  have hj := periodCell_integrable hL (poleRemainder_contDiff hL).continuous
  refine torusGreen_unique hL (hi.add hj) ?_ ?_
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, poleRemainder_integral hL, add_neg_cancel]
  · intro φ hp hφ
    have hc : Continuous (fun y ↦ -(Δ φ y)) := (laplacian_continuous hφ).neg
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (integrable_period_mul hi hc) (integrable_period_mul hj hc),
      localPole_period_test hL hφ, poleRemainder_test hL hp hφ]
    ring

end SeedCore.V5.B8Delta

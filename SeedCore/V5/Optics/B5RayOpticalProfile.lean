import SeedCore.L5_CFLInstabilityAndNonlinearFermat
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Physical optical index of SEED. All regularity assertions are confined to
the exterior where the square root has a positive argument. The exact
radial derivative uses the existing SEED normalization.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_CFLInstabilityAndNonlinearFermat

variable {γ M r : ℝ}

def opticalProfile (γ M r : ℝ) : ℝ := opticalIndex γ (-M / r)

theorem opticalProfile_eq (γ M r : ℝ) :
    opticalProfile γ M r = Real.sqrt ((1 + 2 * γ * M / r) / (1 - 2 * M / r)) := by
  unfold opticalProfile opticalIndex
  rw [show 1 - 2 * γ * (-M / r) = 1 + 2 * γ * M / r by ring,
    show 1 + 2 * (-M / r) = 1 - 2 * M / r by ring]

theorem optical_exterior_signs (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hr : 2 * M < r) :
    0 < r ∧ 0 < 1 - 2 * M / r ∧ 0 < 1 + 2 * γ * M / r := by
  have hr' : 0 < r := by linarith
  have hd : 0 < 1 - 2 * M / r := sub_pos.mpr ((div_lt_iff₀ hr').mpr (by linarith))
  refine ⟨hr', hd, ?_⟩
  have h : 0 ≤ 2 * (1 + γ) * M / r := by
    have h₁ : 0 ≤ 1 + γ := by linarith
    positivity
  rw [show 1 + 2 * γ * M / r = (1 - 2 * M / r) + 2 * (1 + γ) * M / r by ring]
  exact add_pos_of_pos_of_nonneg hd h

theorem opticalProfile_positive (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hr : 2 * M < r) :
    0 < opticalProfile γ M r := by
  obtain ⟨_, hd, hn⟩ := optical_exterior_signs hγ hM hr
  rw [opticalProfile_eq]
  exact Real.sqrt_pos.mpr (div_pos hn hd)

theorem opticalProfile_contDiffAt (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hr : 2 * M < r) :
    ContDiffAt ℝ 2 (opticalProfile γ M) r := by
  obtain ⟨hr', hd, hn⟩ := optical_exterior_signs hγ hM hr
  have h₁ : ContDiffAt ℝ 2 (fun u : ℝ => 1 + 2 * γ * M / u) r :=
    contDiffAt_const.add (contDiffAt_const.div contDiffAt_id hr'.ne')
  have h₂ : ContDiffAt ℝ 2 (fun u : ℝ => 1 - 2 * M / u) r :=
    contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr'.ne')
  rw [show opticalProfile γ M = fun u => Real.sqrt ((1 + 2 * γ * M / u) / (1 - 2 * M / u))
    from funext (opticalProfile_eq γ M)]
  exact (h₁.div h₂ hd.ne').sqrt (div_pos hn hd).ne'

theorem opticalProfile_hasDerivAt (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hr : 2 * M < r) :
    HasDerivAt (opticalProfile γ M) (opticalIndexRadialDeriv γ M r) r := by
  obtain ⟨hr', hd, hn⟩ := optical_exterior_signs hγ hM hr
  exact opticalIndex_radial_hasDerivAt γ M hr' hd hn

/-- For nonnegative γ, SEED's nonzero-index condition excludes the horizon
and all smaller positive radii. -/
theorem opticalProfile_nonzero_exterior (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hr : 0 < r)
    (hp : opticalProfile γ M r ≠ 0) : 2 * M < r := by
  by_contra! hle
  have hd : 1 - 2 * M / r ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith))
  have hn : 0 ≤ 1 + 2 * γ * M / r := by positivity
  rw [opticalProfile_eq] at hp
  exact hp (Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos hn hd))

/-- The angular-momentum threshold at the convenient exterior radius 4M.
This is a sufficient barrier, with no criticality claim. -/
theorem opticalProfile_four_sq (hγ : -1 ≤ γ) (hM : 0 < M) :
    (opticalProfile γ M (4 * M) * (4 * M)) ^ 2 = 16 * (2 + γ) * M ^ 2 := by
  have h : (1 + 2 * γ * M / (4 * M)) / (1 - 2 * M / (4 * M)) = 2 + γ := by
    rw [show 2 * γ * M / (4 * M) = γ / 2 by rw [mul_div_mul_right _ _ hM.ne']; ring,
      show 2 * M / (4 * M) = 1 / 2 by rw [mul_div_mul_right _ _ hM.ne']; norm_num]
    ring
  rw [mul_pow, opticalProfile_eq, h, Real.sq_sqrt (by linarith : 0 ≤ 2 + γ)]
  ring

end SeedCore.V5.B5Ray

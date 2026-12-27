import SeedCore.V5.Green.B8DeltaMomentFilter

/-!
Input mass is preserved exactly, even for discontinuous volume data.
In the finite SEED equation the removed constant is precisely the
volume mean of the input class at every resolution.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {f : R3 → ℝ}

theorem momentSource_bound (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    meshL2 (periodMesh L k) (momentSource hL k z) ≤ ‖z‖ :=
  (tileAverage_bound hL k _).trans (tensorTent_bound hL (periodMesh L k) z)

theorem momentSource_nonneg (hL : 0 < L) {z : periodL2 L}
    (hz : ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ z x) (i : Cube k) :
    0 ≤ momentSource hL k z i := by
  let g := tensorTent hL (periodMesh L k) z
  have he := tileAverage_formula hL (Lp.memLp g) i
  rw [Lp.toLp_coeFn] at he
  change 0 ≤ tileAverage L k g i
  rw [he]
  exact div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset
    (periodTile_subset hL i) (tensorTent_nonneg hL _ hz))) (pow_nonneg (periodMesh_pos hL k).le _)

theorem momentSource_sum (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    (∑ i, momentSource hL k z i) = (∫ x in periodCell L, z x) / periodMesh L k ^ 3 := by
  have he := tileAverage_sum hL k (Lp.memLp (tensorTent hL (periodMesh L k) z))
  rw [Lp.toLp_coeFn, tensorTent_mass] at he
  exact he

theorem momentSource_mass (hL : 0 < L) (k : ℕ)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    periodMesh L k ^ 3 * (∑ i, momentSource hL k (hf.toLp f) i) = ∫ y in periodCell L, f y := by
  have hh := periodMesh_pos hL k
  rw [momentSource_sum, mul_div_cancel₀ _ (by positivity)]
  exact integral_congr_ae hf.coeFn_toLp

theorem momentSource_average (hL : 0 < L) (k : ℕ)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    gridAverage (momentSource hL k (hf.toLp f)) = periodMean L f := by
  have hh := periodMesh_pos hL k
  have hw : L ^ 3 = (((k : ℝ) + 1) * periodMesh L k) ^ 3 :=
    congrArg (fun t : ℝ ↦ t ^ 3) (periodMesh_width L k).symm
  rw [gridAverage, periodMean, ← momentSource_mass hL k hf, cube_card, hw, mul_pow]
  push_cast
  field_simp

theorem momentSource_normalize (hL : 0 < L) (k : ℕ)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    gridNormalized (momentSource hL k (hf.toLp f)) =
      momentSource hL k ((memLp_periodNormalized hf).toLp (periodNormalized L f)) := by
  change _ = momentSource hL k
    (hf.toLp f - periodClass L (continuous_const (y := periodMean L f)))
  rw [map_sub, momentSource_constant]
  funext i
  rw [gridNormalized, momentSource_average hL k hf]
  rfl

theorem momentSolve_lap (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) (i : Cube k) :
    lap (n := side k) (momentSolve hL k (hf.toLp f)) i =
      periodMesh L k ^ 2 * (momentSource hL k (hf.toLp f) i - periodMean L f) := by
  rw [momentSolve, ContinuousLinearMap.comp_apply, gridInverse_lap, gridNormalized,
    momentSource_average hL k hf]

theorem momentSolve_seed_normalized (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) (i : Cube k) :
    momentSolve hL k (hf.toLp f) i = periodMesh L k ^ 2 *
      lapGreen (n := side k)
        (momentSource hL k ((memLp_periodNormalized hf).toLp (periodNormalized L f))) i := by
  rw [momentSolve_seed, momentSource_normalize hL k hf]

end SeedCore.V5.B8Delta

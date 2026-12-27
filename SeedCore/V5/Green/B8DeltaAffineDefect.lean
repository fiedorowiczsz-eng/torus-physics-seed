import SeedCore.V5.Green.B8DeltaTangentMean
import SeedCore.V5.Green.B8DeltaAffineStability

/-!
The reconstructed exact cell averages reproduce the first Taylor
polynomial at the observation point. The remaining terms are volume
means of genuine Taylor remainders over the cell and its forward shifts.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian Set
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {u : R3 → ℝ} {x : R3}

theorem affineProfile_defect_eq (hL : 0 < L) (hp : cubePeriodic L u) (hu : Continuous u)
    {i : Cube k} (hx : x ∈ periodTile L i) :
    affineProfile L k (tileAverage L k (periodClass L hu)) x - u x =
      affineBlend (tileFraction L i x) (tangentMean L i u x 0)
        (fun a ↦ tangentMean L i u x (periodMesh L k • axes a)) := by
  rw [affineProfile_tile hL hx, tangentMean_zero hL i hu]
  simp only [affineOnTile, affineBlend, tangentMean_after hL i hp hu,
    cellLinearTerm, Fin.sum_univ_three]
  ring

theorem affineProfile_defect_bound (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 2 u)
    (k : ℕ) (hx : x ∈ periodCell L) :
    periodMesh L k ^ 3 * (affineProfile L k (tileAverage L k (periodClass L hu.continuous)) x -
      u x) ^ 2 ≤ 49 * tangentBox (periodMesh L k) u x := by
  rw [← periodTile_union hL k, mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  have hh := periodMesh_pos hL k
  let h := periodMesh L k
  let B := tangentBox h u x
  have h₀ : h ^ 3 * tangentMean L i u x 0 ^ 2 ≤ B :=
    tangentMean_square_bound hL hu hi fun a ↦ by rw [PiLp.zero_apply, abs_zero]; exact hh.le
  have h₁ (a : Fin 3) : h ^ 3 * tangentMean L i u x (h • axes a) ^ 2 ≤ B := by
    refine tangentMean_square_bound hL hu hi fun b ↦ ?_
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans ?_
    rw [norm_smul, axes.orthonormal.norm_eq_one, Real.norm_eq_abs, abs_of_pos hh, mul_one]
  rw [affineProfile_defect_eq hL hp hu.continuous hi]
  refine (mul_le_mul_of_nonneg_left (affineBlend_sq (tileFraction_bound hL hi) _ _)
    (by positivity : 0 ≤ periodMesh L k ^ 3)).trans ?_
  rw [Fin.sum_univ_three]
  change h ^ 3 * _ ≤ 49 * B
  linarith [h₁ 0, h₁ 1, h₁ 2]

theorem affineProfile_defect_L2 (hL : 0 < L) (hp : cubePeriodic L u) (hu : ContDiff ℝ 4 u)
    (k : ℕ) :
    ‖affineReconstruction hL k (tileAverage L k (periodClass L hu.continuous)) -
      periodClass L hu.continuous‖ ≤
        672 * (periodMesh L k ^ 2 *
          ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖) := by
  let h := periodMesh L k
  let D := ‖periodClass L (laplacian_continuous (hu.of_le (by norm_num)))‖
  let z := tileAverage L k (periodClass L hu.continuous)
  have hh : 0 < h := periodMesh_pos hL k
  have hd : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf := (memLp_affineProfile hL z).sub (memLp_period_continuous L hu.continuous)
  refine le_of_sq_le_sq ?_ (by positivity)
  change ‖hf.toLp _‖ ^ 2 ≤ (672 * (h ^ 2 * D)) ^ 2
  rw [periodPair_norm_sq]
  apply (mul_le_mul_iff_right₀ (show 0 < h ^ 3 by positivity)).mp
  have hi : IntegrableOn (fun x ↦ (affineProfile L k z x - u x) ^ 2) (periodCell L) volume :=
    hf.integrable_sq
  calc
    _ = ∫ x in periodCell L, h ^ 3 * (affineProfile L k z x - u x) ^ 2 :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ x in periodCell L, 49 * tangentBox h u x := by
      refine integral_mono_ae (hi.const_mul _) ((tangentBox_integrable hd L h).const_mul _) ?_
      filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with x hx
      exact affineProfile_defect_bound hL hp hd k hx
    _ ≤ 49 * ((4 * h) ^ 3 * (12 * h ^ 2 * D) ^ 2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (tangentBox_bound hL hp hu hh) (by norm_num)
    _ = _ := by ring

end SeedCore.V5.B8Delta

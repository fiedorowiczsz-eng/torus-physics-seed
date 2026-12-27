import SeedCore.V5.Green.B8DeltaAffineProfile

/-!
The cellwise affine extension is uniformly bounded in volume L².
Only a finite translate of the weighted sum is used in this estimate.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ}

theorem periodPair_norm_sq {f : R3 → ℝ} (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    ‖hf.toLp f‖ ^ 2 = ∫ y in periodCell L, f y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, periodPair_inner]
  simp only [sq]

theorem affineProfile_tile_bound (hL : 0 < L) (z : Cube k → ℝ) (i : Cube k) :
    (∫ x in periodTile L i, affineProfile L k z x ^ 2) ≤
      periodMesh L k ^ 3 * (7 * (4 * z i ^ 2 + ∑ a, z (after (n := side k) a i) ^ 2)) := by
  have hi : IntegrableOn (fun x ↦ affineProfile L k z x ^ 2) (periodCell L) volume :=
    (memLp_affineProfile hL z).integrable_sq
  let C := 7 * (4 * z i ^ 2 + ∑ a, z (after (n := side k) a i) ^ 2)
  have hc : IntegrableOn (fun _ : R3 ↦ C) (periodTile L i) volume :=
    tile_integrable hL i continuous_const
  refine (integral_mono_ae (hi.mono_set (periodTile_subset hL i)) hc ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (measurableSet_periodTile L i)] with x hx
    rw [affineProfile_tile hL hx]
    exact affineBlend_sq (tileFraction_bound hL hx) _ _
  · rw [setIntegral_const, volumeReal_periodTile hL, smul_eq_mul]

theorem affineReconstruction_bound (hL : 0 < L) (z : Cube k → ℝ) :
    ‖affineReconstruction hL k z‖ ≤ 7 * meshL2 (periodMesh L k) z := by
  have hi : IntegrableOn (fun x ↦ affineProfile L k z x ^ 2) (periodCell L) volume :=
    (memLp_affineProfile hL z).integrable_sq
  have hs (a : Fin 3) : (∑ i, z (after (n := side k) a i) ^ 2) = ∑ i, z i ^ 2 :=
    Equiv.sum_comp (translation (n := side k) a) (fun i ↦ z i ^ 2)
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (meshL2_nonneg _ _))
  rw [affineReconstruction_eq, periodPair_norm_sq, integral_periodTile_sum hL k hi,
    mul_pow, meshL2_sq (periodMesh_pos hL k)]
  refine (Finset.sum_le_sum (fun i _ ↦ affineProfile_tile_bound hL z i)).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm]
  simp only [hs, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat]
  ring

theorem affineReconstruction_mass (hL : 0 < L) (z : Cube k → ℝ) :
    (∫ x in periodCell L, affineReconstruction hL k z x) = periodMesh L k ^ 3 * ∑ i, z i := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hi : IntegrableOn (affineProfile L k z) (periodCell L) volume :=
    (memLp_affineProfile hL z).integrable (by norm_num)
  rw [affineReconstruction_eq, integral_congr_ae (memLp_affineProfile hL z).coeFn_toLp,
    integral_periodTile_sum hL k hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ affineProfile_integral hL z i

end SeedCore.V5.B8Delta

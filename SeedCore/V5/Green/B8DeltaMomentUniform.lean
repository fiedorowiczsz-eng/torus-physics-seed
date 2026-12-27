import SeedCore.V5.Green.B8DeltaKernelHolder
import SeedCore.V5.Green.B8DeltaMomentAlias

/-!
The same finite solve, interpreted on its actual half-open tiles,
converges uniformly to the continuous solution for every L² datum.
The estimate covers traces chosen on the faces and periodic neighbors.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {L h D : ℝ} {k : ℕ} {f : R3 → ℝ} {x : R3}

def momentProfile (hL : 0 < L) (k : ℕ) (z : periodL2 L) :=
  affineProfile L k (momentSolve hL k z)

theorem momentProfile_ae (hL : 0 < L) (k : ℕ) (z : periodL2 L) :
    ⇑(momentInverse hL k z) =ᵐ[volume.restrict (periodCell L)] momentProfile hL k z :=
  (memLp_affineProfile hL (momentSolve hL k z)).coeFn_toLp

theorem meshL2_site (hh : 0 < h) (z : Cube k → ℝ) (i : Cube k) :
    h ^ 3 * z i ^ 2 ≤ meshL2 h z ^ 2 := by
  rw [meshL2_sq hh]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ z j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (by positivity)

theorem momentSolve_site (hL : 0 < L) (z : periodL2 L) (i : Cube k) :
    |momentSolve hL k z i - tileAverage L k (volumeInverse hL z) i| ≤
      3 * √(periodMesh L k) * ‖z‖ := by
  have hh := periodMesh_pos hL k
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hh.le]
  apply (mul_le_mul_iff_right₀ (show 0 < periodMesh L k ^ 3 by positivity)).mp
  refine (meshL2_site hh (momentSolve hL k z - tileAverage L k (volumeInverse hL z)) i).trans ?_
  exact (pow_le_pow_left₀ (meshL2_nonneg _ _) (momentSolve_rate hL k z) 2).trans_eq (by ring)

theorem tileAverage_close (hL : 0 < L) (hf : Continuous f) (i : Cube k)
    (hd : ∀ y ∈ periodTile L i, |f y - f x| ≤ D) :
    |tileAverage L k (periodClass L hf) i - f x| ≤ D := by
  have hh := periodMesh_pos hL k
  have hs : volume (periodTile L i) < ∞ := by rw [volume_periodTile]; finiteness
  have he := norm_setIntegral_le_of_norm_le_const (f := fun y ↦ f y - f x) hs
    (C := D) (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hd y hy)
  rw [integral_sub (tile_integrable hL i hf) (tile_integrable hL i continuous_const),
    setIntegral_const, volumeReal_periodTile hL, smul_eq_mul, Real.norm_eq_abs] at he
  rw [tileAverage_class hL, div_sub' (show periodMesh L k ^ 3 ≠ 0 by positivity), abs_div, abs_of_pos
    (show 0 < periodMesh L k ^ 3 by positivity), div_le_iff₀ (by positivity)]
  exact he

theorem momentSolve_node (hL : 0 < L) (z : periodL2 L) (i : Cube k)
    (hd : ∀ x y, ‖x - y‖ ≤ 4 * periodMesh L k →
      |torusInverseL2 hL z x - torusInverseL2 hL z y| ≤ D) :
    |momentSolve hL k z i - torusInverseL2 hL z (grid (periodMesh L k) i)| ≤
      3 * √(periodMesh L k) * ‖z‖ + D := by
  refine (abs_sub_le _ (tileAverage L k (volumeInverse hL z) i) _).trans
    (add_le_add (momentSolve_site hL z i) ?_)
  rw [volumeInverse, ContinuousLinearMap.comp_apply, periodRestrict_eq]
  refine tileAverage_close hL (torusInverseL2 hL z).continuous i ?_
  intro y hy
  refine hd _ _ ?_
  rw [norm_sub_rev]
  linarith [period_cell_distance (periodMesh_pos hL k) (periodMesh_width L k) hy,
    periodMesh_pos hL k]

theorem affineBlend_close {ρ : Fin 3 → ℝ} {c t : ℝ} {v : Fin 3 → ℝ}
    (hρ : ∀ a, |ρ a| ≤ 1) (hc : |c - t| ≤ D) (hv : ∀ a, |v a - t| ≤ D) :
    |affineBlend ρ c v - t| ≤ 7 * D := by
  rw [show affineBlend ρ c v - t = affineBlend ρ (c - t) (fun a ↦ v a - t) by
    simp only [affineBlend, Fin.sum_univ_three]; ring]
  refine (affineBlend_abs hρ _ _).trans ?_
  rw [Fin.sum_univ_three]
  linarith [hv 0, hv 1, hv 2]

theorem momentProfile_estimate (hL : 0 < L) (k : ℕ) (z : periodL2 L)
    (hd : ∀ x y, ‖x - y‖ ≤ 4 * periodMesh L k →
      |torusInverseL2 hL z x - torusInverseL2 hL z y| ≤ D) (hx : x ∈ periodCell L) :
    |momentProfile hL k z x - torusInverseL2 hL z x| ≤
      7 * (3 * √(periodMesh L k) * ‖z‖ + D + D) := by
  rw [← periodTile_union hL k, mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  have hh := periodMesh_pos hL k
  have hw := periodMesh_width L k
  have hx' := period_cell_distance hh hw hi
  rw [momentProfile, affineProfile_tile hL hi, affineOnTile]
  refine affineBlend_close (tileFraction_bound hL hi) ?_ ?_
  · refine (abs_sub_le _ (torusInverseL2 hL z (grid (periodMesh L k) i)) _).trans
      (add_le_add (momentSolve_node hL z i hd) (hd _ _ ?_))
    linarith
  · intro a
    let j := after (n := side k) a i
    refine (abs_sub_le _ (torusInverseL2 hL z (grid (periodMesh L k) j)) _).trans
      (add_le_add (momentSolve_node hL z j hd) ?_)
    have he := periodic_after (torusInverseL2_periodic hL z) hw i a 0
    rw [add_zero, add_zero] at he
    unfold j
    rw [he]
    refine hd _ _ ?_
    have ht := norm_sub_le_norm_sub_add_norm_sub
      (grid (periodMesh L k) i + periodMesh L k • axes a) (grid (periodMesh L k) i) x
    rw [add_sub_cancel_left, norm_smul, axes.orthonormal.norm_eq_one, Real.norm_eq_abs,
      abs_of_pos hh, mul_one] at ht
    linarith

theorem momentProfile_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ, ∀ z : periodL2 L, ∀ x ∈ periodCell L,
      |momentProfile hL k z x - torusInverseL2 hL z x| ≤ B * √(periodMesh L k) * ‖z‖ := by
  obtain ⟨C, hc, hC⟩ := torusInverseL2_holder
  refine ⟨7 * (3 + 4 * C), by positivity, ?_⟩
  intro L hL k z x hx
  have hh := periodMesh_pos hL k
  refine (momentProfile_estimate hL k z (D := 2 * C * √(periodMesh L k) * ‖z‖) ?_ hx).trans_eq
    (by ring)
  intro x y he
  refine (hC L hL z x y).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ht : √‖x - y‖ ≤ 2 * √(periodMesh L k) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (norm_nonneg _)]
    linarith
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans_eq (by ring)

end SeedCore.V5.B8Delta

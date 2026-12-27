import SeedCore.V5.Hydrogen.B6HilbertOperator
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# B6.1. Zwartość w normie operatorowej

Obcięcie do pierwszych N powłok ma skończony rząd. Przy dodatnim e obliczamy
jego dokładny rząd. Normę błędu osiąga składowa o indeksie N, pierwsza pominięta.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels
open Filter Topology Module

theorem energy_ne_zero {e : ℝ} (he : 0 < e) (k : ℕ) : (energy e k : ℂ) ≠ 0 :=
  fun h => (energy_neg he k).ne (Complex.ofReal_eq_zero.mp h)

theorem energy_tendsto_zero (e : ℝ) :
    Tendsto (fun k => (energy e k : ℂ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun k : ℕ => ((k : ℝ) + 1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [energy, Complex.ofReal_zero] using (hp.const_div_atTop (-e)).ofReal

/-- Skończone obcięcie. W przypadku N = 0 otrzymujemy operator zerowy. -/
def cutoffH (e : ℝ) (N : ℕ) : Hilbert →L[ℂ] Hilbert :=
  multiplier (fun k => if k < N then (energy e k : ℂ) else 0) |e| (abs_nonneg _)
    (fun k => by
      split
      · exact norm_energy_le e k
      · rw [norm_zero]
        exact abs_nonneg _)

theorem cutoffH_apply (e : ℝ) (N : ℕ) (x : Hilbert) (k : ℕ) :
    cutoffH e N x k = if k < N then (energy e k : ℂ) • x k else 0 := by
  rw [cutoffH, multiplier_apply]
  split <;> simp

/-- Poza obcięciem obraz znika. -/
theorem cutoffH_range_tail (e : ℝ) (N : ℕ) (x : LinearMap.range (cutoffH e N).toLinearMap)
    (k : ℕ) (hk : N ≤ k) : x.val k = 0 := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  change cutoffH e N y k = 0
  rw [cutoffH_apply, ite_eq_right (not_lt.mpr hk)]

/-- Współrzędne obrazu obcięcia w skończonym iloczynie bloków. -/
def cutoffEval (e : ℝ) (N : ℕ) :
    LinearMap.range (cutoffH e N).toLinearMap →ₗ[ℂ] ((i : Fin N) → Block i.val) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cutoffEval_injective (e : ℝ) (N : ℕ) : Function.Injective (cutoffEval e N) := by
  intro x y h
  refine Subtype.ext (lp.ext (funext fun k => ?_))
  by_cases hk : k < N
  · exact congrFun h ⟨k, hk⟩
  rw [cutoffH_range_tail e N x k (le_of_not_gt hk), cutoffH_range_tail e N y k (le_of_not_gt hk)]

theorem cutoffH_finiteRank (e : ℝ) (N : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (cutoffH e N).toLinearMap) :=
  FiniteDimensional.of_injective (cutoffEval e N) (cutoffEval_injective e N)

theorem cutoffEval_surjective {e : ℝ} (he : 0 < e) (N : ℕ) :
    Function.Surjective (cutoffEval e N) := by
  intro u
  let v (k : ℕ) : Block k := if hk : k < N then (energy e k : ℂ)⁻¹ • u ⟨k, hk⟩ else 0
  have hv : Memℓp v 2 := by
    refine Memℓp.of_exponent_ge (q := 0) (memℓp_zero ?_) (by simp)
    refine (Set.finite_Iio N).subset fun k hk => ?_
    by_contra h
    exact hk (dite_eq_right (show ¬ k < N from h))
  let x : Hilbert := ⟨v, hv⟩
  refine ⟨(cutoffH e N).rangeRestrict x, ?_⟩
  funext i
  change cutoffH e N x i.val = u i
  rw [cutoffH_apply, ite_eq_left i.isLt]
  change (energy e i.val : ℂ) • v i.val = u i
  rw [show v i.val = (energy e i.val : ℂ)⁻¹ • u i from dite_eq_left i.isLt,
    smul_inv_smul₀ (energy_ne_zero he i.val)]

theorem cutoffH_finrank {e : ℝ} (he : 0 < e) (N : ℕ) :
    finrank ℂ (LinearMap.range (cutoffH e N).toLinearMap) =
      ∑ k ∈ Finset.range N, (k + 1)^2 := by
  let E := LinearEquiv.ofBijective (cutoffEval e N)
    ⟨cutoffEval_injective e N, cutoffEval_surjective he N⟩
  rw [E.finrank_eq, Module.finrank_pi_fintype]
  simp only [block_finrank]
  exact Fin.sum_univ_eq_sum_range (fun k => (k + 1)^2) N

theorem cutoffH_compact (e : ℝ) (N : ℕ) : IsCompactOperator (cutoffH e N) := by
  let := cutoffH_finiteRank e N
  exact (isCompactOperator_of_locallyCompactSpace_dom (cutoffH e N).rangeRestrict).continuous_comp
    continuous_subtypeVal

theorem cutoffH_error_le (e : ℝ) (N : ℕ) :
    ‖pauliH_hilbert e - cutoffH e N‖ ≤ ‖(energy e N : ℂ)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    norm_le_of_block_le (norm_nonneg _) fun k => ?_
  change ‖pauliH_hilbert e x k - cutoffH e N x k‖ ≤ _
  rw [pauliH_hilbert_apply, cutoffH_apply]
  by_cases hk : k < N
  · rw [ite_eq_left hk, sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [ite_eq_right hk, sub_zero, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_energy_antitone e (le_of_not_gt hk)) (norm_nonneg _)

/-- Dokładny błąd w normie operatorowej dla dowolnej rzeczywistej skali. -/
theorem cutoffH_error (e : ℝ) (N : ℕ) :
    ‖pauliH_hilbert e - cutoffH e N‖ = |e| / ((N : ℝ) + 1)^2 := by
  rw [← norm_energy]
  refine le_antisymm (cutoffH_error_le e N) (norm_ge_of_single _ N _ fun u => ?_)
  have hz : cutoffH e N (lp.single (E := Block) 2 N u) = 0 := by
    refine lp.ext (funext fun k => ?_)
    rw [cutoffH_apply]
    by_cases hk : k < N
    · rw [ite_eq_left hk, lp.single_apply_ne _ _ _ hk.ne, smul_zero]
      rfl
    rw [ite_eq_right hk]
    rfl
  rw [sub_apply, hz, sub_zero, pauliH_hilbert_single]

theorem cutoffH_tendsto (e : ℝ) :
    Tendsto (cutoffH e) atTop (𝓝 (pauliH_hilbert e)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (energy_tendsto_zero e).norm
  rw [norm_zero] at h
  refine h.congr (fun n => ?_)
  rw [dist_comm, dist_eq_norm_sub, cutoffH_error, norm_energy]

/-- Granica w normie operatorowej ciągu operatorów skończonego rzędu. -/
theorem pauliH_hilbert_compact (e : ℝ) : IsCompactOperator (pauliH_hilbert e) :=
  isCompactOperator_of_tendsto (cutoffH_tendsto e) (Eventually.of_forall (cutoffH_compact e))

end SeedCore.V5.B6Hilbert
end

import SeedCore.V5.Fock.B6CompactAction

/-!
For scalar functions of the shell number, compactness is equivalent to
norm continuity of the SO(4) orbit. It suffices to test at the identity.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir
open Matrix
open SeedCore.V5.B6Cover SeedCore.V5.B6Hilbert
open scoped Topology InnerProductSpace

namespace SeedCore.V5.B6Action


open Filter

def truncation (N : ℕ) : Op :=
  multiplier (fun k => if k < N then 1 else 0) 1 zero_le_one fun k => by split <;> simp

theorem truncation_apply (N : ℕ) (u : Hilbert) (k : ℕ) :
    truncation N u k = if k < N then u k else 0 := by
  rw [truncation,multiplier_apply]
  split <;> simp

theorem truncation_compact (N : ℕ) : IsCompactOperator (truncation N) := by
  let S := LinearMap.range (truncation N).toLinearMap
  let f : S →ₗ[ℂ] ((i : Fin N) → Block i.val) :=
    { toFun := fun x i => x.val i.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hz (x : S) (k : ℕ) (hk : ¬ k < N) : x.val k = 0 := by
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    exact (truncation_apply N y k).trans (ite_eq_right hk)
  have hi : Function.Injective f := by
    intro x y he
    refine Subtype.ext (lp.ext (funext fun k => ?_))
    by_cases hk : k < N
    · exact congrFun he ⟨k,hk⟩
    rw [hz x k hk,hz y k hk]
  let _ : FiniteDimensional ℂ S := FiniteDimensional.of_injective f hi
  exact (isCompactOperator_of_locallyCompactSpace_dom (truncation N).rangeRestrict).continuous_comp
    continuous_subtypeVal

variable {T : Op} {d : ℕ → ℂ}

theorem Diagonal.cutoff (h : Diagonal T d) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun N => T.comp (truncation N)) atTop (𝓝 T) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hd _ (half_pos hε))
  filter_upwards [eventually_ge_atTop N] with j hj
  rw [dist_comm,dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x =>
    norm_le_of_block_le (half_pos hε).le fun k => ?_
  change ‖T x k - T (truncation j x) k‖ ≤ _
  rw [h,h,truncation_apply]
  by_cases hk : k < j
  · rw [ite_eq_left hk,sub_self,norm_zero]
    exact mul_nonneg (half_pos hε).le (norm_nonneg _)
  rw [ite_eq_right hk,smul_zero,sub_zero,norm_smul]
  have hb := hN k (hj.trans (le_of_not_gt hk))
  rw [dist_zero_right] at hb
  exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)

theorem Diagonal.compact (h : Diagonal T d) (hd : Tendsto d atTop (𝓝 0)) :
    IsCompactOperator T :=
  isCompactOperator_of_tendsto (h.cutoff hd)
    (Eventually.of_forall fun N => (truncation_compact N).clm_comp T)

theorem Diagonal.compact_iff (h : Diagonal T d) :
    (IsCompactOperator T ↔ Continuous (orbit T)) ∧
    (ContinuousAt (orbit T) 1 ↔ Tendsto d atTop (𝓝 0)) :=
  ⟨⟨compact_continuous,fun hc => h.compact (h.vanish hc.continuousAt)⟩,
    ⟨h.vanish,fun hd => (compact_continuous (h.compact hd)).continuousAt⟩⟩

end SeedCore.V5.B6Action

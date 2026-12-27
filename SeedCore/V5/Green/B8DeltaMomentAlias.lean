import SeedCore.V5.Green.B8DeltaAliasing
import SeedCore.V5.Green.B8DeltaMomentOperator

/-!
The second-order operator rate is optimal. A fully explicit unit
source is annihilated by all sampled moments, while its Poisson
solution has norm exactly one over its squared spatial frequency.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

theorem aliasClass_translate (hL : 0 < L) (k : ℕ) (a : Fin 3) :
    periodTranslate hL (periodMesh L k • axes a) (aliasClass L k) = aliasClass L k := by
  rw [aliasClass, periodClass_translate hL (aliasMode_big_period hL k)]
  apply Lp.ext
  refine (periodClass_ae _ _).trans (Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm)
  exact Filter.Eventually.of_forall (aliasMode_periodic (periodMesh_pos hL k) a)

theorem aliasClass_translateLap (hL : 0 < L) (k : ℕ) (a : Fin 3) :
    translateLap hL (periodMesh L k • axes a) (aliasClass L k) = 0 := by
  have he := congrArg (periodTranslate hL (-(periodMesh L k • axes a))) (aliasClass_translate hL k a)
  rw [periodTranslate_add, neg_add_cancel, periodTranslate_zero] at he
  rw [translateLap, aliasClass_translate, ← he, sub_self, zero_add]

theorem tensorTent_aliasClass (hL : 0 < L) (k : ℕ) :
    tensorTent hL (periodMesh L k) (aliasClass L k) = 0 := by
  let h := periodMesh L k
  have hh : 0 < h := periodMesh_pos hL k
  have hd : ContDiff ℝ 2 (aliasMode h) := (aliasMode_smooth h).of_le (by norm_num)
  have he := tensorTent_trace hL (aliasMode_big_period hL k) hd h
  have hc : -(periodClass L (laplacian_continuous hd)) = meshFrequency h ^ 2 • aliasClass L k := by
    change periodClass L (laplacian_continuous hd).neg = _
    rw [aliasClass, ← periodClass_smul]
    apply Lp.ext
    refine (periodClass_ae _ _).trans (Filter.EventuallyEq.trans ?_ (periodClass_ae _ _).symm)
    exact Filter.Eventually.of_forall (congrFun (aliasMode_laplacian h))
  have hz (a : Fin 3) : translateLap hL (h • axes a)
      (transverseFilter hL h a (aliasClass L k)) = 0 := by
    have hu := congrArg (transverseFilter hL h a) (aliasClass_translateLap hL k a)
    simp only [translateLap, map_add, map_sub, map_zero, transverseFilter_translate] at hu
    exact hu
  rw [hc, map_smul] at he
  have ht : h ^ 2 • meshFrequency h ^ 2 • tensorTent hL h (aliasClass L k) = 0 :=
    he.trans (Finset.sum_eq_zero fun a _ ↦ hz a)
  exact (smul_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left (by positivity))).resolve_left
    (by unfold meshFrequency; positivity)

def aliasUnit (L : ℝ) (k : ℕ) := ‖aliasClass L k‖⁻¹ • aliasClass L k

theorem aliasUnit_norm (hL : 0 < L) (k : ℕ) : ‖aliasUnit L k‖ = 1 := by
  have hp := norm_pos_iff.mpr (aliasClass_ne_zero hL k)
  rw [aliasUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']

theorem momentSource_alias (hL : 0 < L) (k : ℕ) : momentSource hL k (aliasUnit L k) = 0 := by
  rw [aliasUnit, map_smul, momentSource, ContinuousLinearMap.comp_apply, tensorTent_aliasClass,
    map_zero, smul_zero]

theorem momentInverse_alias (hL : 0 < L) (k : ℕ) : momentInverse hL k (aliasUnit L k) = 0 := by
  rw [momentInverse, ContinuousLinearMap.comp_apply, momentSolve, ContinuousLinearMap.comp_apply,
    momentSource_alias, map_zero, map_zero]

theorem aliasUnit_inverse_norm (hL : 0 < L) (k : ℕ) :
    ‖volumeInverse hL (aliasUnit L k)‖ = periodMesh L k ^ 2 / (4 * π ^ 2) := by
  have he : meshFrequency (periodMesh L k) ^ 2 • volumeInverse hL (aliasUnit L k) = aliasUnit L k := by
    rw [aliasUnit, map_smul, smul_comm, aliasClass_inverse]
  have hi := congrArg norm he
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), aliasUnit_norm hL, meshFrequency,
    div_pow] at hi
  have hh := periodMesh_pos hL k
  field_simp at hi ⊢
  linarith

theorem momentInverse_sharp (hL : 0 < L) (k : ℕ) :
    periodMesh L k ^ 2 / (4 * π ^ 2) ≤ ‖momentInverse hL k - volumeInverse hL‖ ∧
      ‖momentInverse hL k - volumeInverse hL‖ ≤ 693 * periodMesh L k ^ 2 := by
  refine ⟨?_, momentInverse_rate hL k⟩
  have he := (momentInverse hL k - volumeInverse hL).le_opNorm (aliasUnit L k)
  rw [sub_apply, momentInverse_alias, zero_sub, norm_neg, aliasUnit_inverse_norm hL,
    aliasUnit_norm hL, mul_one] at he
  exact he

theorem momentSource_recovery_lower (hL : 0 < L) (k : ℕ)
    (R : (Cube k → ℝ) → periodL2 L) :
    ∃ z : periodL2 L, ‖z‖ = 1 ∧ momentSource hL k z = 0 ∧
      periodMesh L k ^ 2 / (4 * π ^ 2) ≤ ‖R (momentSource hL k z) - volumeInverse hL z‖ := by
  let z := aliasUnit L k
  let w := volumeInverse hL z
  have ht : 2 * ‖w‖ ≤ ‖R 0 - w‖ + ‖R 0 + w‖ := by
    have he := norm_sub_le (R 0 + w) (R 0 - w)
    rw [show R 0 + w - (R 0 - w) = (2 : ℝ) • w by rw [two_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), add_comm] at he
    exact he
  have hw : ‖w‖ = periodMesh L k ^ 2 / (4 * π ^ 2) := aliasUnit_inverse_norm hL k
  have hz : momentSource hL k z = 0 := momentSource_alias hL k
  by_cases hb : ‖w‖ ≤ ‖R 0 - w‖
  · exact ⟨z, aliasUnit_norm hL k, hz, by rw [hz, ← hw]; exact hb⟩
  · refine ⟨-z, by rw [norm_neg]; exact aliasUnit_norm hL k, by rw [map_neg, hz, neg_zero], ?_⟩
    rw [map_neg, hz, neg_zero, map_neg, sub_neg_eq_add, ← hw]
    change ‖w‖ ≤ ‖R 0 + w‖
    linarith

end SeedCore.V5.B8Delta

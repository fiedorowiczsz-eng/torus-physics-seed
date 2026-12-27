import SeedCore.V5.Green.B8DeltaElectric

/-!
The first weak derivatives require only C¹ tests. Their classical
representatives are locally integrable on the full space. The same
regularization proves the weak Gauss law with this regularity alone.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Laplacian Real Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : R3 → F}

theorem coulombField_axis_locallyIntegrable (a : Fin 3) :
    LocallyIntegrable (fun x ↦ coulombField x a) volume := by
  refine coulombField_locallyIntegrable.mono ?_ (Eventually.of_forall fun x ↦ PiLp.norm_apply_le _ _)
  simp_rw [coulombField_apply]
  exact (show Measurable (fun x : R3 ↦ x a / (4 * π * ‖x‖ ^ 3)) by fun_prop).aestronglyMeasurable

theorem integrable_coulombField_smul (a : Fin 3) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ coulombField x a • φ x) volume :=
  (coulombField_axis_locallyIntegrable a).integrable_smul_right_of_hasCompactSupport hφ hc

theorem tendsto_integral_fieldReg_smul (a : Fin 3) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ ↦ ∫ x, fieldReg ε a x • φ x) (𝓝 0)
      (𝓝 (∫ x, coulombField x a • φ x)) := by
  have hi : LocallyIntegrable (fun x ↦ ‖coulombField x‖) volume :=
    coulombField_locallyIntegrable.mono coulombField_measurable.aestronglyMeasurable.norm
      (Eventually.of_forall fun x ↦ (norm_norm _).le)
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖‖coulombField x‖ • φ x‖)
    ?_ ?_ (hi.integrable_smul_right_of_hasCompactSupport hφ hc).norm ?_
  · filter_upwards with ε
    exact (show Measurable (fieldReg ε a) by unfold fieldReg; fun_prop).aestronglyMeasurable.smul
      hφ.aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with x
    rw [norm_smul, norm_smul, norm_norm]
    exact mul_le_mul_of_nonneg_right (fieldReg_bound ε a x) (norm_nonneg _)
  · filter_upwards [volume.ae_ne (0 : R3)] with x hx
    exact (fieldReg_tendsto hx a).smul tendsto_const_nhds

theorem coulombField_weak_gradient (a : Fin 3) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, coulombField x a • φ x) = ∫ x, green x • along (axes a) φ x := by
  have he := (tendsto_integral_fieldReg_smul a hφ.continuous hc).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_nhds_unique he (((tendsto_integral_greenReg_smul
    (along_continuous hφ (axes a)) (along_compact hc _)).mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hg : ContDiff ℝ 1 (greenReg ε) := (greenReg_contDiff hε).of_le (by norm_num)
  rw [integral_smul_along hg hφ hc, fieldReg_eq_along hε]
  simp only [Pi.neg_apply, neg_smul, integral_neg]

theorem fieldReg_gauss {ε : ℝ} (hε : 0 < ε) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∑ a, ∫ x, fieldReg ε a x • (-along (axes a) φ x)) = ∫ x, source ε x • φ x := by
  have hg := greenReg_contDiff hε
  have hl (x : R3) : Δ (greenReg ε) x =
      ∑ a, along (axes a) (along (axes a) (greenReg ε)) x :=
    laplacian_eq_sum_along axes hg.contDiffAt
  rw [← neg_laplacian_greenReg hε]
  simp only [fieldReg_eq_along hε, Pi.neg_apply, neg_smul, smul_neg, neg_neg, hl, Finset.sum_smul]
  rw [integral_neg, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun a _ ↦ integral_smul_along (along_contDiff hg _) hφ hc (axes a)
  · exact fun a _ ↦ integrable_smul_test (along_continuous (along_contDiff hg _) _)
      hφ.continuous hc

theorem coulombField_gauss [CompleteSpace F] (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∑ a, ∫ x, coulombField x a • (-along (axes a) φ x)) = φ 0 := by
  have ht : Tendsto (fun ε : ℝ ↦ ∑ a, ∫ x, fieldReg ε a x • (-along (axes a) φ x)) (𝓝 0)
      (𝓝 (∑ a, ∫ x, coulombField x a • (-along (axes a) φ x))) := by
    refine tendsto_finsetSum _ fun a _ ↦ ?_
    exact tendsto_integral_fieldReg_smul a (along_continuous hφ (axes a)).neg (along_compact hc _).neg
  refine tendsto_nhds_unique (ht.mono_left nhdsWithin_le_nhds)
    ((tendsto_integral_source_smul hφ.continuous hc).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (fieldReg_gauss hε hφ hc).symm

end SeedCore.V5.B8Delta

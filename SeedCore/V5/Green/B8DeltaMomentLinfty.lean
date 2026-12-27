import SeedCore.V5.Green.B8DeltaMomentUniform

/-!
Realization of the finite reconstruction and its continuum target
in volume L∞. This compares the same operators as in volume L², now
with the norm given by the essential supremum.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal BoundedContinuousFunction Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ}

abbrev periodLinfty (L : ℝ) := Lp ℝ ∞ (volume.restrict (periodCell L))

def periodSupRestrict (L : ℝ) : (R3 →ᵇ ℝ) →L[ℝ] periodLinfty L := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  exact BoundedContinuousFunction.toLp ∞ _ ℝ

theorem periodSupRestrict_ae (L : ℝ) (g : R3 →ᵇ ℝ) :
    ⇑(periodSupRestrict L g) =ᵐ[volume.restrict (periodCell L)] g := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  exact g.coeFn_toLp ∞ _ ℝ

theorem memLp_affineProfile_top (hL : 0 < L) (b : Cube k → ℝ) :
    MemLp (affineProfile L k b) ∞ (volume.restrict (periodCell L)) := by
  refine memLp_top_of_bound (memLp_affineProfile hL b).aestronglyMeasurable (7 * ‖b‖) ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with x hx
  rw [← periodTile_union hL k, mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [affineProfile_tile hL hi, Real.norm_eq_abs, ← sub_zero (affineOnTile _ _ _ _)]
  have he (j : Cube k) : |b j - 0| ≤ ‖b‖ := by
    rw [sub_zero, ← Real.norm_eq_abs]; exact norm_le_pi_norm b j
  exact affineBlend_close (tileFraction_bound hL hi) (he i) (fun _ ↦ he _)

def affineSupReconstruction (hL : 0 < L) (k : ℕ) :
    (Cube k → ℝ) →L[ℝ] periodLinfty L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b ↦ (memLp_affineProfile_top hL b).toLp (affineProfile L k b)
      map_add' := by
        intro a b
        apply Lp.ext
        refine (memLp_affineProfile_top hL (a + b)).coeFn_toLp.trans
          ((memLp_affineProfile hL (a + b)).coeFn_toLp.symm.trans ?_)
        change ⇑(affineReconstruction hL k (a + b)) =ᵐ[_] _
        rw [map_add]
        exact (Lp.coeFn_add _ _).trans (((memLp_affineProfile hL a).coeFn_toLp.add
          (memLp_affineProfile hL b).coeFn_toLp).trans
            ((memLp_affineProfile_top hL a).add (memLp_affineProfile_top hL b)).coeFn_toLp.symm)
      map_smul' := by
        intro c b
        apply Lp.ext
        refine (memLp_affineProfile_top hL (c • b)).coeFn_toLp.trans
          ((memLp_affineProfile hL (c • b)).coeFn_toLp.symm.trans ?_)
        change ⇑(affineReconstruction hL k (c • b)) =ᵐ[_] _
        rw [map_smul]
        refine (Lp.coeFn_smul _ _).trans (EventuallyEq.trans ?_
          ((memLp_affineProfile_top hL b).const_smul c).coeFn_toLp.symm)
        filter_upwards [(memLp_affineProfile hL b).coeFn_toLp] with y hy
        exact congrArg (c • ·) hy }

theorem affineSupReconstruction_ae (hL : 0 < L) (b : Cube k → ℝ) :
    ⇑(affineSupReconstruction hL k b) =ᵐ[volume.restrict (periodCell L)] affineProfile L k b :=
  (memLp_affineProfile_top hL b).coeFn_toLp

def uniformInverse (hL : 0 < L) := (periodSupRestrict L).comp (torusInverseL2 hL)

def uniformMomentInverse (hL : 0 < L) (k : ℕ) :=
  (affineSupReconstruction hL k).comp (momentSolve hL k)

theorem affineSup_error_ae (hL : 0 < L) (b : Cube k → ℝ) (z : periodL2 L) :
    ⇑(affineSupReconstruction hL k b - uniformInverse hL z) =ᵐ[volume.restrict (periodCell L)]
      (fun x ↦ affineProfile L k b x - torusInverseL2 hL z x) :=
  (Lp.coeFn_sub _ _).trans ((affineSupReconstruction_ae hL b).sub
    (periodSupRestrict_ae L (torusInverseL2 hL z)))

theorem uniformMomentInverse_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      ‖uniformMomentInverse hL k - uniformInverse hL‖ ≤ B * √(periodMesh L k) := by
  obtain ⟨B, hb, hB⟩ := momentProfile_rate
  refine ⟨B, hb, ?_⟩
  intro L hL k
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro z
  rw [sub_apply, uniformMomentInverse, ContinuousLinearMap.comp_apply]
  refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L),
    affineSup_error_ae hL (momentSolve hL k z) z] with x hx he
  rw [he, Real.norm_eq_abs]
  exact hB L hL k z x hx

theorem uniformMomentInverse_tendsto (hL : 0 < L) :
    Tendsto (uniformMomentInverse hL) atTop (𝓝 (uniformInverse hL)) := by
  obtain ⟨B, _, hB⟩ := uniformMomentInverse_rate
  have ht := (periodMesh_tendsto L).sqrt.const_mul B
  rw [Real.sqrt_zero, mul_zero] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun k ↦ norm_nonneg _) (hB L hL) ht)

end SeedCore.V5.B8Delta

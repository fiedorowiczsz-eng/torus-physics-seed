import SeedCore.V5.Green.B8DeltaAffineTile

/-!
A finite affine extension of grid values, with one value and three
forward increments per cell. It is linear into the actual volume L²
space. Averaging the reconstruction recovers the grid exactly.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {x : R3}

def affineOnTile (L : ℝ) (z : Cube k → ℝ) (i : Cube k) (x : R3) :=
  affineBlend (tileFraction L i x) (z i) (fun a ↦ z (after (n := side k) a i))

def affineProfile (L : ℝ) (k : ℕ) (z : Cube k → ℝ) (x : R3) :=
  ∑ i, (periodTile L i).indicator (affineOnTile L z i) x

theorem affineProfile_tile (hL : 0 < L) {i : Cube k} (hx : x ∈ periodTile L i) (z : Cube k → ℝ) :
    affineProfile L k z x = affineOnTile L z i x := by
  rw [affineProfile, Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hj
    have hne : x ∉ periodTile L j := fun hy ↦ hj (cell_unique (periodMesh_pos hL k) hy hx)
    exact indicator_of_notMem hne (affineOnTile L z j)
  · simp

theorem affineOnTile_continuous (L : ℝ) (z : Cube k → ℝ) (i : Cube k) :
    Continuous (affineOnTile L z i) := by
  unfold affineOnTile affineBlend tileFraction
  fun_prop

theorem memLp_affineProfile (hL : 0 < L) (z : Cube k → ℝ) :
    MemLp (affineProfile L k z) 2 (volume.restrict (periodCell L)) := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hm : Measurable (affineProfile L k z) := Finset.measurable_fun_sum _ fun i _ ↦
    (affineOnTile_continuous L z i).measurable.indicator (measurableSet_periodTile L i)
  refine MemLp.of_bound hm.aestronglyMeasurable (7 * ‖z‖) ?_
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with x hx
  rw [← periodTile_union hL k, mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [affineProfile_tile hL hi, Real.norm_eq_abs]
  refine (affineBlend_abs (tileFraction_bound hL hi) _ _).trans ?_
  have hb (j : Cube k) : |z j| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z j
  calc
    _ ≤ 4 * ‖z‖ + ∑ _a : Fin 3, ‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (hb i) (by norm_num)) (Finset.sum_le_sum fun _ _ ↦ hb _)
    _ = _ := by simp [nsmul_eq_mul]; ring

def affineReconstruction (hL : 0 < L) (k : ℕ) : (Cube k → ℝ) →L[ℝ] periodL2 L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (memLp_affineProfile hL z).toLp (affineProfile L k z)
      map_add' := by
        intro u v
        apply Lp.ext
        refine (memLp_affineProfile hL (u + v)).coeFn_toLp.trans
          (Filter.EventuallyEq.trans ?_ ((memLp_affineProfile hL u).add
            (memLp_affineProfile hL v)).coeFn_toLp.symm)
        filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with x hx
        rw [← periodTile_union hL k, mem_iUnion] at hx
        obtain ⟨i, hi⟩ := hx
        simp only [Pi.add_apply, affineProfile_tile hL hi, affineOnTile, affineBlend,
          add_sub_add_comm, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c z
        apply Lp.ext
        refine (memLp_affineProfile hL (c • z)).coeFn_toLp.trans
          (Filter.EventuallyEq.trans ?_ ((memLp_affineProfile hL z).const_smul c).coeFn_toLp.symm)
        filter_upwards [ae_restrict_mem (measurableSet_periodCell L)] with x hx
        rw [← periodTile_union hL k, mem_iUnion] at hx
        obtain ⟨i, hi⟩ := hx
        simp only [Pi.smul_apply, smul_eq_mul, affineProfile_tile hL hi, affineOnTile, affineBlend,
          ← mul_sub, mul_left_comm _ c, ← Finset.mul_sum, mul_add] }

theorem affineReconstruction_eq (hL : 0 < L) (z : Cube k → ℝ) :
    affineReconstruction hL k z =
      (memLp_affineProfile hL z).toLp (affineProfile L k z) := rfl

theorem affineProfile_integral (hL : 0 < L) (z : Cube k → ℝ) (i : Cube k) :
    (∫ x in periodTile L i, affineProfile L k z x) = periodMesh L k ^ 3 * z i := by
  have he : Set.EqOn (affineProfile L k z) (affineOnTile L z i) (periodTile L i) :=
    fun _ hx ↦ affineProfile_tile hL hx z
  rw [setIntegral_congr_fun (measurableSet_periodTile L i) he]
  let d := fun a ↦ z (after (n := side k) a i) - z i
  have hc (a : Fin 3) : Continuous (fun x ↦ tileFraction L i x a * d a) :=
    (tileFraction_continuous L i a).mul continuous_const
  have hi : Continuous (fun x ↦ ∑ a, tileFraction L i x a * d a) :=
    continuous_finsetSum _ fun a _ ↦ hc a
  change (∫ x in periodTile L i, z i + ∑ a, tileFraction L i x a * d a) = _
  rw [integral_add (tile_integrable hL i continuous_const) (tile_integrable hL i hi),
    setIntegral_const, volumeReal_periodTile hL, smul_eq_mul,
    integral_finsetSum _ (fun a _ ↦ tile_integrable hL i (hc a))]
  simp only [integral_mul_const, tileFraction_mean hL, zero_mul, Finset.sum_const_zero, add_zero]

theorem tileAverage_reconstruction (hL : 0 < L) (z : Cube k → ℝ) :
    tileAverage L k (affineReconstruction hL k z) = z := by
  funext i
  have hh := periodMesh_pos hL k
  rw [affineReconstruction_eq, tileAverage_formula hL, affineProfile_integral hL]
  field_simp

end SeedCore.V5.B8Delta

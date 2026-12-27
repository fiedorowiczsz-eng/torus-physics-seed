import SeedCore.V5.Green.B8DeltaCenteredKernel
import SeedCore.V5.Green.B8DeltaCenteredTransport

/-!
Comparison in the same L² space for every width and every positive
period. Centering has one asymptotic coefficient on the full sequence
and gives strict improvement for all sufficiently large even widths.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ}

def centeredKernelError (L : ℝ) (k : ℕ) :=
  √(∫ y in periodCell L, ‖centeredGridKernel L k y - torusGreen L y‖ ^ 2)

theorem centeredKernelError_eq_dist (hL : 0 < L) (k : ℕ) :
    centeredKernelError L k =
      dist ((memLp_centeredGridKernel L k 2).toLp (centeredGridKernel L k))
        ((memLp_torusGreen hL (p := 2) two_ne_zero ENNReal.ofNat_ne_top (by norm_num)).toLp
          (torusGreen L)) := by
  have hm := (memLp_centeredGridKernel L k 2).sub
    (memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num))
  rw [dist_eq_norm]
  change centeredKernelError L k = ‖hm.toLp _‖
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, centeredKernelError, Real.sqrt_eq_rpow, one_div (2 : ℝ)]
  simp only [Pi.sub_apply, Real.rpow_two]

theorem centeredKernelError_eq_placed (hL : 0 < L) (k : ℕ) :
    centeredKernelError L k = placedDistance 0 k (periodMesh L k) := by
  have hh := periodMesh_pos hL k
  have hw : width k * periodMesh L k = L := periodMesh_width L k
  have hp : MemLp (physicalKernel L) 2 (volume.restrict (periodCell L)) :=
    (memLp_congr_ae (physicalKernel_ae hL)).mpr
      (memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num))
  have hm := (memLp_centeredGridKernel L k 2).sub hp
  have hi : IntegrableOn (fun y ↦ ‖centeredGridKernel L k y - physicalKernel L y‖ ^ 2)
      (periodCell L) volume := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [centeredKernelError, placedDistance]
  congr 1
  calc
    _ = ∫ y in periodCell L, ‖centeredGridKernel L k y - physicalKernel L y‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [physicalKernel_ae hL] with y hy
      rw [hy]
    _ = ∫ y in placedDomain 0 k (periodMesh L k),
        ‖centeredGridKernel L k (wrap L y) - physicalKernel L (wrap L y)‖ ^ 2 :=
      (integral_centered_wrap hh hw hi).symm
    _ = _ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := placedDomain 0 k (periodMesh L k))
        (f := fun x ↦ ‖placedError 0 k (periodMesh L k) x‖ ^ 2) (by
          intro y hy
          rw [placedError, indicator_of_notMem hy, norm_zero, zero_pow (by decide : 2 ≠ 0)])]
      refine setIntegral_congr_fun (measurableSet_placedDomain _ _ _) fun y hy ↦ ?_
      rw [centeredGridKernel_wrap hL hy, (physicalKernel_periodic hL).wrap_eq,
        placedError, indicator_of_mem hy, Pi.sub_apply, hw]

theorem centeredKernelError_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 8 ≤ width k → ∀ L : ℝ, 0 < L →
      |centeredKernelError L k / √(periodMesh L k) - errorCoefficient 0| ≤ C / width k := by
  obtain ⟨C, hc, hC⟩ := placedDistance_mesh_rate
  refine ⟨C, hc, ?_⟩
  intro k hk L hL
  rw [centeredKernelError_eq_placed hL]
  exact hC 0 k hk _ (periodMesh_pos hL k)

theorem centeredKernelError_ratio_limit {α : Type*} {l : Filter α} {k : α → ℕ} {P : α → ℝ}
    (hk : Tendsto k l atTop) (hp : ∀ᶠ j in l, 0 < P j) :
    Tendsto (fun j ↦ centeredKernelError (P j) (k j) / √(periodMesh (P j) (k j)))
      l (𝓝 (errorCoefficient 0)) := by
  refine (placedDistance_ratio_limit (h := fun j ↦ periodMesh (P j) (k j)) 0 hk
    (hp.mono fun j hj ↦ periodMesh_pos hj (k j))).congr' ?_
  filter_upwards [hp] with j hj
  rw [centeredKernelError_eq_placed hj]

theorem centeredKernelError_odd_width (hL : 0 < L) (n : ℕ) :
    centeredKernelError L (2 * n) = torusKernelError L (2 * n) := by
  rw [centeredKernelError, centeredGridKernel_odd_width hL, torusKernelError]

theorem centeredKernelError_even_width_lt :
    ∀ᶠ n in atTop, ∀ L : ℝ, 0 < L →
      centeredKernelError L (2 * n + 1) < torusKernelError L (2 * n + 1) := by
  filter_upwards [even_width_centering_improves] with n hn
  intro L hL
  rw [centeredKernelError_eq_placed hL]
  exact hn L hL

theorem centeredGridKernel_even_width_dist_lt :
    ∀ᶠ n in atTop, ∀ L : ℝ, ∀ hL : 0 < L,
      let k := 2 * n + 1
      let g := (memLp_torusGreen hL (p := 2) two_ne_zero ENNReal.ofNat_ne_top (by norm_num)).toLp
        (torusGreen L)
      dist ((memLp_centeredGridKernel L k 2).toLp (centeredGridKernel L k)) g <
        dist ((memLp_torusGridKernel_all hL k 2).toLp (torusGridKernel L k)) g := by
  filter_upwards [centeredKernelError_even_width_lt] with n hn
  intro L hL
  exact (centeredKernelError_eq_dist hL _).symm.trans_lt ((hn L hL).trans_eq
    (torusKernelError_eq_dist hL _))

theorem centeredGridKernel_tendsto_L2 (hL : 0 < L) :
    Tendsto (fun k ↦ (memLp_centeredGridKernel L k 2).toLp (centeredGridKernel L k)) atTop
      (𝓝 ((memLp_torusGreen hL (p := 2) two_ne_zero ENNReal.ofNat_ne_top
        (by norm_num)).toLp (torusGreen L))) := by
  have he := (centeredKernelError_ratio_limit (P := fun _ ↦ L) tendsto_id
    (Eventually.of_forall fun _ ↦ hL)).mul (periodMesh_tendsto L).sqrt
  rw [Real.sqrt_zero, mul_zero] at he
  refine tendsto_iff_dist_tendsto_zero.mpr (he.congr' (Eventually.of_forall fun k ↦ ?_))
  rw [id_eq, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (periodMesh_pos hL k)).ne',
    centeredKernelError_eq_dist hL]

theorem centeredKernelError_even_ratio_limit {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 < P n) :
    Tendsto (fun n ↦ centeredKernelError (P n) (2 * n + 1) / torusKernelError (P n) (2 * n + 1))
      atTop (𝓝 (errorCoefficient 0 / errorCoefficient 1)) := by
  have he := (centeredKernelError_ratio_limit (parityIndex_tendsto 1) hp).div
    (torusKernelError_parity_limit 1 tendsto_id hp) (errorCoefficient_pos 1).ne'
  refine he.congr' ?_
  filter_upwards [hp] with n hn
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (periodMesh_pos hn (parityIndex 1 n))).ne' _ _

end SeedCore.V5.B8Delta

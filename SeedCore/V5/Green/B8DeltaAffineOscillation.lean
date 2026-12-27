import SeedCore.V5.Green.B8DeltaMomentLinfty
import SeedCore.V5.Green.B8DeltaKernelOscillation

/-!
A bound in the essential supremum norm controls every interior value
of an affine piece. Any centered second difference inside one open
tile hence bounds the approximation error from below.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Metric Set Filter
open scoped ENNReal

namespace SeedCore.V5.B8Delta

variable {L D : ℝ} {k : ℕ} {x v : R3}

theorem continuous_le_interior {f : R3 → ℝ} {s : Set R3} (hf : Continuous f)
    (hu : ∀ᵐ y ∂volume.restrict s, f y ≤ D) (hx : x ∈ interior s) : f x ≤ D := by
  have he : (fun y ↦ min (f y) D) =ᵐ[volume.restrict (interior s)] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset hu] with y hy
    exact min_eq_left hy
  exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq he isOpen_interior
    (hf.min continuous_const).continuousOn hf.continuousOn hx)

theorem affineSup_error_interior (hL : 0 < L) (b : Cube k → ℝ) (z : periodL2 L)
    {i : Cube k} (hx : x ∈ interior (periodTile L i)) :
    |affineOnTile L b i x - torusInverseL2 hL z x| ≤
      ‖affineSupReconstruction hL k b - uniformInverse hL z‖ := by
  let e := affineSupReconstruction hL k b - uniformInverse hL z
  have he : ∀ᵐ y ∂volume.restrict (periodCell L), ‖e y‖ ≤ ‖e‖ := by
    rw [Lp.norm_def, toReal_eLpNorm]
    exact ae_le_lpNorm_exponent_top (Lp.memLp e)
  refine continuous_le_interior
    ((affineOnTile_continuous L b i).sub (torusInverseL2 hL z).continuous).abs ?_ hx
  have hs := periodTile_subset hL i
  filter_upwards [ae_restrict_mem (measurableSet_periodTile L i),
    ae_restrict_of_ae_restrict_of_subset hs he,
    ae_restrict_of_ae_restrict_of_subset hs (affineSup_error_ae hL b z)] with y hy hb he'
  unfold e at hb
  rwa [he', Real.norm_eq_abs, affineProfile_tile hL hy] at hb

theorem affineOnTile_midpoint (L : ℝ) (b : Cube k → ℝ) (i : Cube k) (x v : R3) :
    midpointDefect (affineOnTile L b i) x v = 0 := by
  simp only [midpointDefect, affineOnTile, affineBlend, tileFraction, Fin.sum_univ_three,
    PiLp.add_apply, PiLp.sub_apply]
  ring

theorem affineSup_midpoint_bound (hL : 0 < L) (b : Cube k → ℝ) (z : periodL2 L)
    {i : Cube k} (hx : x ∈ interior (periodTile L i))
    (hp : x + v ∈ interior (periodTile L i)) (hm : x - v ∈ interior (periodTile L i)) :
    midpointDefect (torusInverseL2 hL z) x v ≤
      4 * ‖affineSupReconstruction hL k b - uniformInverse hL z‖ := by
  have he := affineOnTile_midpoint L b i x v
  unfold midpointDefect at he ⊢
  linarith [(abs_le.mp (affineSup_error_interior hL b z hx)).1,
    (abs_le.mp (affineSup_error_interior hL b z hp)).2,
    (abs_le.mp (affineSup_error_interior hL b z hm)).2]

def centralTilePoint (L : ℝ) (k : ℕ) : R3 :=
  periodOffset k (periodMesh L k) L + WithLp.toLp 2 (fun _ ↦ periodMesh L k / 2)

theorem centralTilePoint_ball (L : ℝ) (k : ℕ) :
    ball (centralTilePoint L k) (periodMesh L k / 2) ⊆ interior (periodTile L (center k)) := by
  refine interior_maximal ?_ isOpen_ball
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  refine mem_cell.mpr fun a ↦ ?_
  have he := (PiLp.norm_apply_le (y - centralTilePoint L k) a).trans_lt hy
  rw [Real.norm_eq_abs, PiLp.sub_apply, centralTilePoint, PiLp.add_apply, abs_lt] at he
  change -(periodMesh L k / 2) < y a -
    (periodOffset k (periodMesh L k) L a + periodMesh L k / 2) ∧ _ at he
  change _ ∧ y a - (periodOffset k (periodMesh L k) L a + periodMesh L k / 2) <
    periodMesh L k / 2 at he
  rw [grid_center, PiLp.zero_apply, PiLp.sub_apply]
  constructor <;> linarith

theorem centralTilePoint_bound (hL : 0 < L) (k : ℕ) (b : Cube k → ℝ) (z : periodL2 L)
    (hv : ‖v‖ < periodMesh L k / 2) :
    midpointDefect (torusInverseL2 hL z) (centralTilePoint L k) v ≤
      4 * ‖affineSupReconstruction hL k b - uniformInverse hL z‖ := by
  have hs := centralTilePoint_ball L k
  refine affineSup_midpoint_bound hL b z (hs (mem_ball_self (half_pos (periodMesh_pos hL k))))
    (hs ?_) (hs ?_)
  · rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
  · rwa [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]

end SeedCore.V5.B8Delta

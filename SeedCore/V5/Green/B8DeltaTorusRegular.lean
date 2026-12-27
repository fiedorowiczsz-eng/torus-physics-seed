import SeedCore.V5.Green.B8DeltaTorusRemainder

/-!
Pointwise identification of the volume representative in the open cube,
and a genuinely periodic representative on all of Euclidean space.
Across each seam the latter is C² and solves the classical Poisson equation.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter InnerProductSpace Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R : ℝ} {x : R3}

theorem localPole_contDiffAt (hR : 0 < R) (hne : x ≠ 0) : ContDiffAt ℝ 2 (localPole R) x :=
  (green_harmonicAt hne).1.sub ((outerKernel_contDiff hR).of_le (by norm_num)).contDiffAt

theorem torusGreen_split (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0) :
    torusGreen L x = localPole (L / 8) x + poleRemainder L x := by
  let U := periodInterior L ∩ {y : R3 | y ≠ 0}
  have ho : IsOpen U := (isOpen_periodInterior L).inter (isClosed_singleton (X := R3) (x := 0)).isOpen_compl
  have hs : U ⊆ periodCell L := fun _ hy ↦ mem_periodCell_of_abs_lt hy.1
  have he := ae_restrict_of_ae_restrict_of_subset hs (torusGreen_split_ae hL)
  have hc : ContinuousOn (localPole (L / 8) + poleRemainder L) U := by
    intro y hy
    exact ((localPole_contDiffAt (by positivity) hy.2).continuousAt.add
      (poleRemainder_contDiff hL).continuous.continuousAt).continuousWithinAt
  have hd : ContinuousOn (torusGreen L) U :=
    fun _ hy ↦ (torusGreen_continuousAt hL hy.1 hy.2).continuousWithinAt
  exact (Measure.eqOn_open_of_ae_eq he ho hc hd (show x ∈ U from ⟨hx, hne⟩)).symm

theorem torusGreen_near_pole (hL : 0 < L) (hx : ‖x‖ < L / 8) (hne : x ≠ 0) :
    torusGreen L x = green x + poleRemainder L x := by
  have hi : x ∈ periodInterior L := mem_period_window (A := 2) le_rfl (by linarith)
  rw [torusGreen_split hL hi hne, localPole_inner (by positivity) hx]

theorem torusGreen_split_nhds (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0) :
    torusGreen L =ᶠ[𝓝 x] localPole (L / 8) + poleRemainder L := by
  filter_upwards [(isOpen_periodInterior L).eventually_mem hx, eventually_ne_nhds hne] with y hy hn
  exact torusGreen_split hL hy hn

theorem torusGreen_contDiffAt (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0) :
    ContDiffAt ℝ 2 (torusGreen L) x :=
  ((localPole_contDiffAt (by positivity) hne).add
    (poleRemainder_contDiff hL).contDiffAt).congr_of_eventuallyEq
      (torusGreen_split_nhds hL hx hne)

theorem split_laplacian (hL : 0 < L) (hx : x ∈ periodCell L) (hne : x ≠ 0) :
    Δ (localPole (L / 8) + poleRemainder L) x = 1 / L ^ 3 := by
  have hR : 0 < L / 8 := by positivity
  have hu : ContDiff ℝ 2 (outerKernel (L / 8)) :=
    (outerKernel_contDiff hR).of_le (by norm_num)
  rw [(localPole_contDiffAt hR hne).laplacian_add (poleRemainder_contDiff hL).contDiffAt,
    poleRemainder_laplacian hL, periodShell_eq hL hx, shellSource, localPole,
    (green_harmonicAt hne).1.laplacian_sub hu.contDiffAt, laplacian_green_of_ne_zero hne]
  ring

theorem torusGreen_laplacian (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0) :
    Δ (torusGreen L) x = 1 / L ^ 3 := by
  rw [(laplacian_congr_nhds (torusGreen_split_nhds hL hx hne)).eq_of_nhds,
    split_laplacian hL (mem_periodCell_of_abs_lt hx) hne]

/-- A periodic lift, with an arbitrary finite value at each pole. -/
def periodicGreen (L : ℝ) : R3 → ℝ :=
  localPole (L / 8) ∘ wrap L + poleRemainder L

theorem periodicGreen_periodic (hL : 0 < L) : cubePeriodic L (periodicGreen L) := by
  intro a y
  simp only [periodicGreen, Pi.add_apply, Function.comp_apply, cubePeriodic_wrap hL a y,
    poleRemainder_periodic hL a y]

theorem periodicGreen_at_cell (hL : 0 < L) (hx : x ∈ periodCell L) :
    periodicGreen L =ᶠ[𝓝 x] localPole (L / 8) + poleRemainder L := by
  have he : ∀ᶠ y in 𝓝 x, ∀ a, |y a| < L - L / 4 := by
    refine eventually_all.mpr fun a ↦ ?_
    have hc : Continuous (fun z : R3 ↦ |z a|) := by fun_prop
    have hu := mem_periodCell.mp hx a
    have hb : |x a| < L - L / 4 := by rw [abs_lt]; constructor <;> linarith
    exact hc.continuousAt.eventually (gt_mem_nhds hb)
  have hs (y : R3) (hy : localPole (L / 8) y ≠ 0) (a : Fin 3) : |y a| ≤ L / 4 := by
    have hu := PiLp.norm_apply_le y a
    rw [Real.norm_eq_abs] at hu
    exact hu.trans (le_of_not_gt fun h ↦ hy (localPole_outer (by positivity) (by linarith)))
  filter_upwards [he] with y hy
  simp only [periodicGreen, Pi.add_apply, Function.comp_apply,
    periodize_eq hL (by linarith : L / 4 < L / 2) hs hy]

theorem periodicGreen_eq_ae (hL : 0 < L) :
    periodicGreen L =ᵐ[volume.restrict (periodCell L)] torusGreen L := by
  filter_upwards [ae_restrict_mem (measurableSet_periodCell L), torusGreen_split_ae hL] with y hy he
  exact (periodicGreen_at_cell hL hy).eq_of_nhds.trans he

theorem periodicGreen_eq (hL : 0 < L) (hx : x ∈ periodInterior L) (hne : x ≠ 0) :
    periodicGreen L x = torusGreen L x :=
  (periodicGreen_at_cell hL (mem_periodCell_of_abs_lt hx)).eq_of_nhds.trans
    (torusGreen_split hL hx hne).symm

theorem periodicGreen_chart (hL : 0 < L) (x : R3) :
    periodicGreen L =ᶠ[𝓝 x] fun y ↦
      (localPole (L / 8) + poleRemainder L) (y + -periodShift L x) := by
  have ht : Tendsto (fun y ↦ y + -periodShift L x) (𝓝 x) (𝓝 (wrap L x)) := by
    rw [wrap, sub_eq_add_neg]
    exact tendsto_id.add_const _
  filter_upwards [ht.eventually (periodicGreen_at_cell hL (wrap_mem hL x))] with y hy
  rw [← sub_eq_add_neg, ← ((periodicGreen_periodic hL).shift_period x).sub_eq y]
  exact hy

/-- All points including the seams, with the lattice of poles removed. -/
theorem periodicGreen_classical (hL : 0 < L) (hne : wrap L x ≠ 0) :
    ContDiffAt ℝ 2 (periodicGreen L) x ∧ Δ (periodicGreen L) x = 1 / L ^ 3 := by
  have he := periodicGreen_chart hL x
  have hc : ContDiffAt ℝ 2 (localPole (L / 8) + poleRemainder L) (x + -periodShift L x) := by
    rw [← sub_eq_add_neg]
    exact (localPole_contDiffAt (by positivity) hne).add (poleRemainder_contDiff hL).contDiffAt
  constructor
  · exact (hc.comp x (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq he
  · rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_translate, ← sub_eq_add_neg]
    exact split_laplacian hL (wrap_mem hL x) hne

end SeedCore.V5.B8Delta

import SeedCore.V5.Green.B8DeltaSampleCompare
import SeedCore.V5.Green.B8DeltaShellScale

/-!
Comparison on a shell of radius comparable with the whole period.
The two inverse operators commute, so two powers of the mesh are
gained while the derivative estimates supply the inverse cubic decay.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R M₂ M₄ : ℝ} {a : R3} {f : R3 → ℝ} {m n : ℕ}

theorem periodize_derivative_bound {M : ℝ} (hL : 0 < L) (hr : R < L / 2)
    (hs : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ R)
    (hb : ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ M) (x : R3) :
    ‖iteratedFDeriv ℝ n (f ∘ wrap L) x‖ ≤ M := by
  let y := wrap L x
  have he : f ∘ wrap L =ᶠ[𝓝 y] f := by
    have hu : ∀ᶠ z in 𝓝 y, ∀ i, |z i| < L - R := by
      refine eventually_all.mpr fun i ↦ ?_
      have hc : Continuous (fun z : R3 ↦ |z i|) := by fun_prop
      have hy := mem_periodCell.mp (wrap_mem hL x) i
      have hi : |y i| < L - R := by unfold y; rw [abs_lt]; constructor <;> linarith
      exact hc.continuousAt.eventually (gt_mem_nhds hi)
    filter_upwards [hu] with z hz
    exact periodize_eq hL hr hs hz
  have hp := ((cubePeriodic_comp_wrap hL f).derivative n).wrap_eq x
  rw [← hp, (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  exact hb _

theorem meshGap_periodic_bound (hL : 0 < L) (hp : cubePeriodic L (f ∘ wrap L))
    (hf : ContDiff ℝ 4 (f ∘ wrap L))
    (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 (f ∘ wrap L) y‖ ≤ M₂)
    (h₄ : ∀ y, ‖iteratedFDeriv ℝ 4 (f ∘ wrap L) y‖ ≤ M₄)
    (m n : ℕ) (x : R3) :
    |meshGap L m n f x| ≤ 3 * L ^ 2 * (3 * L ^ 2 * M₄ / 4 + 8 * M₂) * meshSquares L m n := by
  have hc : ∀ k y,
      |torusSample L k (-(Δ (f ∘ wrap L))) y - periodNormalized L (f ∘ wrap L) y| ≤
        (3 * L ^ 2 * M₄ / 4 + 8 * M₂) * periodMesh L k ^ 2 := by
    intro k y
    have he := meshNewton_periodic_shift_bound hp (periodMesh_width L k) (periodMesh_pos hL k)
      hf h₂ h₄ y (center k)
    rw [grid_center, zero_add, meshNewton_center k (periodMesh_pos hL k)] at he
    exact he
  have he := torusSample_compare hL hc m n x
  have he' := torusSample_compare hL hc n m x
  rw [torusSample_comm, abs_sub_comm] at he
  rw [meshSquares, mul_add, add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add he he')

theorem shiftedShell_support (hR : 0 < R) (ha : ‖a‖ ≤ R) (z : R3)
    (hz : shellSource R (z + a) ≠ 0) : ∀ i, |z i| ≤ 3 * R := by
  intro i
  have hu := PiLp.norm_apply_le z i
  rw [Real.norm_eq_abs] at hu
  have he := norm_sub_norm_le z (-a)
  rw [norm_neg, sub_neg_eq_add] at he
  exact hu.trans (le_of_not_gt fun h ↦ hz (shellSource_outer hR (by linarith)))

theorem coarse_shell_constant (hR : 0 < R) (hL : 0 < L) (hr : L ≤ 16 * R)
    (h₂ : 0 ≤ M₂) (h₄ : 0 ≤ M₄) :
    3 * L ^ 2 * (3 * L ^ 2 * (M₄ / R ^ 7) / 4 + 8 * (M₂ / R ^ 5)) ≤
      3 * 16 ^ 2 * (3 * 16 ^ 2 * M₄ / 4 + 8 * M₂) / R ^ 3 := by
  calc
    _ ≤ 3 * (16 * R) ^ 2 * (3 * (16 * R) ^ 2 * (M₄ / R ^ 7) / 4 + 8 * (M₂ / R ^ 5)) := by
      gcongr
    _ = _ := by field_simp

theorem meshGap_coarse_shell :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L R : ℝ, 0 < R → 8 * R ≤ L → L ≤ 16 * R →
      ∀ a : R3, ‖a‖ ≤ R → ∀ m n x,
      |meshGap L m n (fun z ↦ shellSource R (z + a)) x| ≤
        C / R ^ 3 * meshSquares L m n := by
  obtain ⟨M₂, M₄, h₂₀, h₄₀, h₂, h₄⟩ :=
    compact_derivative_bounds (shellSource_four one_pos) (shellSource_compact one_pos)
  refine ⟨3 * 16 ^ 2 * (3 * 16 ^ 2 * M₄ / 4 + 8 * M₂), by positivity, ?_⟩
  intro L R hR hr hL a ha m n x
  have hp : 0 < L := by linarith
  have he : 3 * R < L / 2 := by linarith
  let g := fun z ↦ shellSource R (z + a)
  have hg : ContDiff ℝ 4 g := (shellSource_four hR).comp (by fun_prop)
  have hs : ∀ z, g z ≠ 0 → ∀ i, |z i| ≤ 3 * R := shiftedShell_support hR ha
  have hd : ContDiff ℝ 4 (g ∘ wrap L) := periodize_contDiff (n := 4) hp he hs hg
  have hg₂ : ∀ z, ‖iteratedFDeriv ℝ 2 (g ∘ wrap L) z‖ ≤ M₂ / R ^ 5 :=
    periodize_derivative_bound hp he hs (shellSource_derivative hR (by decide : 2 ≤ 4) h₂ a)
  have hg₄ : ∀ z, ‖iteratedFDeriv ℝ 4 (g ∘ wrap L) z‖ ≤ M₄ / R ^ 7 :=
    periodize_derivative_bound hp he hs (shellSource_derivative hR le_rfl h₄ a)
  exact (meshGap_periodic_bound hp (cubePeriodic_comp_wrap hp g) hd hg₂ hg₄ m n x).trans
    (mul_le_mul_of_nonneg_right (coarse_shell_constant hR hp hL h₂₀ h₄₀)
      (meshSquares_nonneg L m n))

end SeedCore.V5.B8Delta

import SeedCore.V5.Green.B8DeltaShellIntegral
import SeedCore.V5.Green.B8DeltaShellGap

/-!
Second-order convergence for compact densities with a constant uniform
in the physical period. No alignment of the two comparison grids and
no relation between the rates of refinement and expansion are required.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R : ℝ} {k : ℕ} {f : R3 → ℝ}

theorem compact_test_radius (hc : HasCompactSupport f) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x, R ≤ ‖x‖ → f x = 0 := by
  obtain ⟨R, _, hR⟩ := compact_test_bound hc
  exact ⟨max R 1, le_max_right _ _, fun x hx ↦ hR x ((le_max_left _ _).trans hx)⟩

theorem support_coords (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (y : R3) (hy : f y ≠ 0) (a : Fin 3) : |y a| ≤ R := by
  have he := PiLp.norm_apply_le y a
  rw [Real.norm_eq_abs] at he
  exact he.trans (le_of_not_gt fun h ↦ hy (hs y h.le))

theorem meshGap_compact (hr : 1 ≤ R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℝ, 64 * R ≤ L → ∀ m n, periodMesh L m ≤ 1 → periodMesh L n ≤ 1 →
      ∀ x, |meshGap L m n f x| ≤ D * meshSquares L m n := by
  have hR : 0 < R := by linarith
  have hd := compactCore_contDiff hR hf hc
  have hk := compactCore_compact hR hs
  obtain ⟨M₂, M₄, h₂₀, h₄₀, h₂, h₄⟩ := compact_derivative_bounds hd hk
  obtain ⟨C, hC, hu⟩ := meshGap_shell
  let A := 6 * (2 * (4 * R + 2) + 5) ^ 2 * M₄ / 4 + 2 * M₂
  have ha : 0 ≤ A := by unfold A; positivity
  have hv : 0 ≤ (∫ y, ‖f y‖) := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨A + C / R ^ 3 * (∫ y, ‖f y‖), by positivity, ?_⟩
  intro L hL m n hm hn x
  have hp : 64 ≤ L := by linarith
  have he := meshGap_laplacian hp (by positivity : 0 < 4 * R) (by linarith) hm hn hd hk
    (compactCore_zero hR hs) h₂ h₄ x
  have ht := meshGap_shellAverage_bound (L := L) (m := m) (n := n) hR hf.continuous hc hs x
    (fun a ha ↦ hu L R hp hr (by linarith) a ha m n hm hn x)
  conv_lhs => rw [compactCore_decomposition hR (hf.of_le (by norm_num)) hc, meshGap_sub]
  exact (abs_sub _ _).trans ((add_le_add he ht).trans_eq (by unfold A; ring))

theorem periodObservation_tendsto (hL : 0 < L) (hR : R < L / 2)
    (hs : ∀ y, R ≤ ‖y‖ → f y = 0) (hf : ContDiff ℝ 4 f) (x : R3) :
    Tendsto (fun k ↦ periodObservation L k f x) atTop (𝓝 (torusPotential L (f ∘ wrap L) x)) :=
  torusSample_tendsto hL (cubePeriodic_comp_wrap hL f)
    (periodize_contDiff (n := 4) hL hR (support_coords hs) hf) x

theorem periodObservation_rate (hr : 1 ≤ R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℝ, 64 * R ≤ L → ∀ k, periodMesh L k ≤ 1 → ∀ x,
      |periodObservation L k f x - torusPotential L (f ∘ wrap L) x| ≤ D * periodMesh L k ^ 2 := by
  obtain ⟨D, hd, hu⟩ := meshGap_compact hr hs hf hc
  refine ⟨D, hd, ?_⟩
  intro L hL k hk x
  have ht := periodObservation_tendsto (by linarith : 0 < L) (by linarith : R < L / 2) hs hf x
  have he := (((periodMesh_tendsto L).pow 2).const_add (periodMesh L k ^ 2)).const_mul D
  rw [zero_pow (by decide : 2 ≠ 0), add_zero] at he
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub ht).abs) he ?_
  filter_upwards [(periodMesh_tendsto L).eventually (ge_mem_nhds one_pos)] with n hn
  exact hu L hL k n hk hn x

theorem meshNewton_eq_periodObservation (hL : 0 < L) (hR : R < L / 2)
    (hs : ∀ y, R ≤ ‖y‖ → f y = 0) (i : Cube k) :
    meshNewton k (periodMesh L k) f i =
      periodObservation L k f (grid (periodMesh L k) i) := by
  rw [periodObservation, ← meshNewton_eq_torusSample hL (cubePeriodic_comp_wrap hL f),
    meshNewton_eq, meshNewton_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi (a : Fin 3) : |grid (periodMesh L k) j a| < L - R := by
    have hu := grid_in_closed_period (periodMesh_pos hL k) (periodMesh_width L k) j a
    linarith
  rw [Function.comp_apply, periodize_eq hL hR (support_coords hs) hi]

theorem meshNewton_uniform_period_bound (hr : 1 ≤ R) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℝ, 64 * R ≤ L → ∀ k, periodMesh L k ≤ 1 → ∀ i : Cube k,
      |meshNewton k (periodMesh L k) f i -
        torusPotential L (f ∘ wrap L) (grid (periodMesh L k) i)| ≤ D * periodMesh L k ^ 2 := by
  obtain ⟨D, hd, hu⟩ := periodObservation_rate hr hs hf hc
  refine ⟨D, hd, ?_⟩
  intro L hL k hk i
  rw [meshNewton_eq_periodObservation (by linarith : 0 < L) (by linarith : R < L / 2) hs]
  exact hu L hL k hk _

/-- Uniform in L, k and the observation site, including seam sites. -/
theorem meshNewton_uniform_period_rate (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℝ in atTop, ∀ k, periodMesh L k ≤ 1 → ∀ i : Cube k,
      |meshNewton k (periodMesh L k) f i -
        torusPotential L (f ∘ wrap L) (grid (periodMesh L k) i)| ≤ D * periodMesh L k ^ 2 := by
  obtain ⟨R, hr, hs⟩ := compact_test_radius hc
  obtain ⟨D, hd, hu⟩ := meshNewton_uniform_period_bound hr hs hf hc
  exact ⟨D, hd, (eventually_ge_atTop (64 * R)).mono hu⟩

end SeedCore.V5.B8Delta

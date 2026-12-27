import SeedCore.V5.Green.B8DeltaTorusScale

/-!
Comparison at one physical point on two arbitrary grids. Recentering at
a nearest site keeps the support estimate local even when a test crosses
the seam of the sampling grid.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter InnerProductSpace Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R M₂ M₄ : ℝ} {k m n : ℕ} {f g : R3 → ℝ}

/-- Discrete inverse applied to the periodic extension of f. -/
def periodObservation (L : ℝ) (k : ℕ) (f : R3 → ℝ) (x : R3) :=
  torusSample L k (f ∘ wrap L) x

def meshGap (L : ℝ) (m n : ℕ) (f : R3 → ℝ) (x : R3) :=
  periodObservation L m f x - periodObservation L n f x

def meshSquares (L : ℝ) (m n : ℕ) := periodMesh L m ^ 2 + periodMesh L n ^ 2

theorem meshSquares_nonneg (L : ℝ) (m n : ℕ) : 0 ≤ meshSquares L m n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem meshGap_sub (L : ℝ) (m n : ℕ) (f g : R3 → ℝ) (x : R3) :
    meshGap L m n (f - g) x = meshGap L m n f x - meshGap L m n g x := by
  have he : (f - g) ∘ wrap L = (f ∘ wrap L) - (g ∘ wrap L) := rfl
  simp only [meshGap, periodObservation, he, torusSample_sub]
  ring

theorem cubePeriodic_comp_wrap (hL : 0 < L) (f : R3 → ℝ) : cubePeriodic L (f ∘ wrap L) :=
  fun a z ↦ congrArg f (cubePeriodic_wrap hL a z)

theorem periodObservation_periodic (hL : 0 < L) (k : ℕ) (f : R3 → ℝ) :
    cubePeriodic L (periodObservation L k f) := by
  intro a x
  simp only [periodObservation, torusSample, sampledPotential, ← add_assoc,
    cubePeriodic_comp_wrap hL f a _]

theorem periodObservation_shift (hL : 64 ≤ L) (hR : R ≤ L / 3)
    (hs : ∀ y, f y ≠ 0 → ∀ a, |y a| ≤ R)
    {d : R3} (hd : ‖d‖ ≤ 2) (p : Cube k) :
    periodObservation L k f (grid (periodMesh L k) p + d) =
      meshNewton k (periodMesh L k) (fun y ↦ f (y + d)) p := by
  have hp : 0 < L := by linarith
  have hu := meshNewton_eq_torusSample hp ((cubePeriodic_comp_wrap hp f).translate d) p
  simp only [torusSample, add_assoc] at hu
  rw [periodObservation, torusSample, ← hu, meshNewton_eq, meshNewton_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi (a : Fin 3) : |(grid (periodMesh L k) i + d) a| < L - R := by
    have hc := (PiLp.norm_apply_le d a).trans hd
    rw [Real.norm_eq_abs] at hc
    rw [PiLp.add_apply]
    have hb := grid_in_closed_period (periodMesh_pos hp k) (periodMesh_width L k) i a
    exact (abs_add_le _ _).trans_lt (by linarith)
  rw [Function.comp_apply, periodize_eq hp (by linarith : R < L / 2) hs hi]

theorem laplacian_support_coords (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (y : R3) (hy : (-(Δ f)) y ≠ 0) (a : Fin 3) : |y a| ≤ R := by
  have hi := PiLp.norm_apply_le y a
  rw [Real.norm_eq_abs] at hi
  refine hi.trans (le_of_not_gt fun h ↦ hy ?_)
  have he : f =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with z hz
    exact hs z (le_of_lt hz)
  rw [Pi.neg_apply, (laplacian_congr_nhds he).eq_of_nhds]
  simp

theorem periodObservation_compact (hL : 64 ≤ L) (hr : 0 < R) (hR : R ≤ L / 3)
    (hh : periodMesh L k ≤ 1) (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f)
    (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M₂) (h₄ : ∀ y, ‖iteratedFDeriv ℝ 4 f y‖ ≤ M₄)
    (x : R3) :
    |periodObservation L k (-(Δ f)) x - periodSolution L f (wrap L x)| ≤
      (6 * (2 * (R + 2) + 5) ^ 2 * M₄ / 4 + 2 * M₂) * periodMesh L k ^ 2 := by
  have hp : 0 < L := by linarith
  have hh' := periodMesh_pos hp k
  obtain ⟨p, hu, _⟩ := periodField_node hp k (wrap_mem hp x)
  let d := wrap L x - grid (periodMesh L k) p
  have hd : ‖d‖ ≤ 2 := by unfold d; rw [norm_sub_rev]; linarith
  have he : grid (periodMesh L k) p + d = wrap L x := add_sub_cancel _ _
  let g := fun y ↦ f (y + d)
  have hg : ContDiff ℝ 4 g := by unfold g; fun_prop
  have hk : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.addRight d)
  have hs' (y : R3) (hy : R + 2 ≤ ‖y‖) : g y = 0 := by
    apply hs
    have h := norm_sub_norm_le y (-d)
    rw [sub_neg_eq_add, norm_neg] at h
    linarith
  have hw : R + 2 + 2 * periodMesh L k ≤ (↑(k / 2) : ℝ) * periodMesh L k := by
    have hi : (k : ℝ) + 1 ≤ 2 * (↑(k / 2) : ℝ) + 2 := by
      exact_mod_cast (show k + 1 ≤ 2 * (k / 2) + 2 by omega)
    linarith [mul_le_mul_of_nonneg_right hi hh'.le, periodMesh_width L k]
  have hb := meshNewton_fixed_bound hh' hh (by positivity : 0 < R + 2) hw
    (periodMesh_width L k) hs' hg hk
    (fun z ↦ by unfold g; rw [iteratedFDeriv_comp_add_right]; exact h₂ _)
    (fun z ↦ by unfold g; rw [iteratedFDeriv_comp_add_right]; exact h₄ _) p
  rw [← (periodObservation_periodic hp k (-(Δ f))).wrap_eq x]
  have hobs := periodObservation_shift hL hR (laplacian_support_coords hs) hd p
  rw [he] at hobs
  rw [hobs]
  simpa only [g, laplacian_translate, Pi.neg_apply, periodSolution, Pi.sub_apply,
    integral_add_right_eq_self, he] using hb

theorem meshGap_laplacian (hL : 64 ≤ L) (hr : 0 < R) (hR : R ≤ L / 3)
    (hm : periodMesh L m ≤ 1) (hn : periodMesh L n ≤ 1)
    (hf : ContDiff ℝ 4 f) (hc : HasCompactSupport f) (hs : ∀ y, R ≤ ‖y‖ → f y = 0)
    (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ M₂) (h₄ : ∀ y, ‖iteratedFDeriv ℝ 4 f y‖ ≤ M₄)
    (x : R3) :
    |meshGap L m n (-(Δ f)) x| ≤
      (6 * (2 * (R + 2) + 5) ^ 2 * M₄ / 4 + 2 * M₂) * meshSquares L m n := by
  rw [meshGap, meshSquares, mul_add]
  have he := periodObservation_compact hL hr hR hn hf hc hs h₂ h₄ x
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans (add_le_add
    (periodObservation_compact hL hr hR hm hf hc hs h₂ h₄ x) he)

end SeedCore.V5.B8Delta

import SeedCore.V5.Green.B8DeltaIntegerReflection
import SeedCore.V5.Green.B8DeltaIntegerSlope

/-!
The finite and infinite lattice Green functions have identical point
sources near the origin. A quadratic polynomial removes the remaining
background exactly. The result is a discrete harmonic function, even
in each coordinate, with vanishing axial second differences at zero.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B8Delta

def harmonicImage (k : ℕ) (m : Z3) :=
  finiteKernel k m - infiniteGreen m - ‖integerPoint m‖ ^ 2 / (6 * width k ^ 3)

theorem integerLap_div (f : Z3 → ℝ) (c : ℝ) (m : Z3) :
    integerLap (fun i ↦ f i / c) m = integerLap f m / c := by
  rw [integerLap, integerLap, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem harmonicImage_lap {k : ℕ} {m : Z3} (hm : ‖integerPoint m‖ < width k / 2) :
    integerLap (harmonicImage k) m = 0 := by
  have he : harmonicImage k = finiteKernel k - infiniteGreen -
      (fun n ↦ ‖integerPoint n‖ ^ 2 / (6 * width k ^ 3)) := by
    funext n
    rw [Pi.sub_apply, Pi.sub_apply]
    rfl
  rw [he, integerLap_sub, integerLap_sub, integerLap_finiteKernel hm, infiniteGreen_lap,
    integerLap_div (fun n ↦ ‖integerPoint n‖ ^ 2), integerLap_square, width, ← div_div,
    show (-6 : ℝ) / 6 = -1 by norm_num]
  ring

theorem harmonicImage_even (k : ℕ) : integerEven (harmonicImage k) := by
  intro a m
  rw [harmonicImage, harmonicImage, finiteKernel_even k a m, infiniteGreen_even a m,
    integerPoint_flip, norm_flipPoint]

theorem integerPoint_axis (a : Fin 3) : integerPoint (integerAxis a) = axes a := by
  simpa only [integerPoint_zero, zero_add] using integerPoint_add_axis 0 a

theorem harmonicImage_edge (k : ℕ) (a : Fin 3) :
    harmonicImage k (integerAxis a) = harmonicImage k 0 := by
  rw [harmonicImage, harmonicImage, integerPoint_axis, axes.orthonormal.norm_eq_one,
    integerPoint_zero, norm_zero]
  rw [show finiteKernel k (integerAxis a) = finiteKernel k 0 - (1 - 1 / width k ^ 3) / 6 by
        linarith only [finiteKernel_neighbor_drop k a],
    show infiniteGreen (integerAxis a) = infiniteGreen 0 - 1 / 6 by
        linarith only [infiniteGreen_neighbor_drop a]]
  ring

theorem harmonicImage_curvature_zero (k : ℕ) (a : Fin 3) :
    integerCurvature a (harmonicImage k) 0 = 0 := by
  have he := harmonicImage_even k a (integerAxis a)
  rw [integerFlip_axis] at he
  rw [integerCurvature, zero_add, zero_sub, he, harmonicImage_edge]
  ring

theorem finiteKernel_image_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ m : Z3, ‖integerPoint m‖ < width k / 2 →
      |finiteKernel k m - infiniteGreen m| ≤ B / width k := by
  obtain ⟨C, hc, hC⟩ := pointGreen_infinite_volume
  obtain ⟨A, hA⟩ := unitRegular_compact.exists_bound_of_continuous unitRegular_contDiff.continuous
  have ha := (norm_nonneg _).trans (hA 0)
  refine ⟨C + A, by positivity, ?_⟩
  intro k m hm
  have hp := width_pos k
  have hu := hC k (integerNode k m)
  rw [integerOffset_node hm, grid_integerNode hm] at hu
  have he : |smoothVolume (width k) (integerPoint m)| ≤ A / width k := by
    rw [smoothVolume, inv_mul_eq_div, abs_div, abs_of_pos hp, ← Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (hA _) hp.le
  have hs : C / width k ^ 3 ≤ C / width k := by
    apply div_le_div_of_nonneg_left hc.le hp
    exact le_self_pow₀ (by unfold width; simp) (by decide)
  have ht := abs_sub_le (finiteKernel k m - infiniteGreen m)
    (smoothVolume (width k) (integerPoint m)) 0
  rw [sub_zero, sub_zero] at ht
  rw [add_div]
  exact ht.trans (add_le_add (hu.trans hs) he)

theorem harmonicImage_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, integerHarmonicBound (harmonicImage k) (width k / 2) (A / width k) := by
  obtain ⟨B, hb, hB⟩ := finiteKernel_image_bound
  refine ⟨B + 1, by positivity, ?_⟩
  intro k m hm
  have hp := width_pos k
  refine ⟨?_, harmonicImage_lap hm⟩
  rw [harmonicImage, add_div]
  refine (abs_sub _ _).trans (add_le_add (hB k m hm) ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖integerPoint m‖ ^ 2 / (6 * width k ^ 3))]
  calc
    _ ≤ width k ^ 2 / (6 * width k ^ 3) := by gcongr; linarith
    _ = (1 / 6) / width k := by field_simp
    _ ≤ 1 / width k := div_le_div_of_nonneg_right (by norm_num) hp.le

end SeedCore.V5.B8Delta

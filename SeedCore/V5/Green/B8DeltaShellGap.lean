import SeedCore.V5.Green.B8DeltaCoarseShell

/-!
Enlarge a shell dyadically until it is comparable with the whole period.
Each change of scale is the negative Laplacian of a compact potential.
Its cost decays like the inverse cube of its radius, so the resulting
bound does not grow with the number of scales.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Laplacian

namespace SeedCore.V5.B8Delta

variable {L R M₂ M₄ : ℝ} {a : R3}

theorem annulus_constant (hr : 1 ≤ R) (h₄ : 0 ≤ M₄) :
    6 * (2 * (5 * R + 2) + 5) ^ 2 * (M₄ / R ^ 5) / 4 + 2 * (M₂ / R ^ 3) ≤
      (6 * 19 ^ 2 * M₄ / 4 + 2 * M₂) / R ^ 3 := by
  have hp : 0 < R := by linarith
  calc
    _ ≤ 6 * (19 * R) ^ 2 * (M₄ / R ^ 5) / 4 + 2 * (M₂ / R ^ 3) := by
      gcongr
      linarith
    _ = _ := by field_simp

theorem meshGap_annulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L R : ℝ, 64 ≤ L → 1 ≤ R → 16 * R ≤ L →
      ∀ a : R3, ‖a‖ ≤ R → ∀ m n, periodMesh L m ≤ 1 → periodMesh L n ≤ 1 →
      ∀ x, |meshGap L m n (fun z ↦ shellSource (2 * R) (z + a)) x -
        meshGap L m n (fun z ↦ shellSource R (z + a)) x| ≤
          C / R ^ 3 * meshSquares L m n := by
  obtain ⟨M₂, M₄, h₂₀, h₄₀, h₂, h₄⟩ :=
    compact_derivative_bounds (annulusKernel_contDiff one_pos) (annulusKernel_compact one_pos)
  refine ⟨6 * 19 ^ 2 * M₄ / 4 + 2 * M₂, by positivity, ?_⟩
  intro L R hL hR hr a ha m n hm hn x
  have hp : 0 < R := by linarith
  let g := fun z ↦ annulusKernel R (z + a)
  have hg : ContDiff ℝ 4 g := (annulusKernel_contDiff hp).comp (by fun_prop)
  have hc : HasCompactSupport g := (annulusKernel_compact hp).comp_homeomorph (Homeomorph.addRight a)
  have hs (z : R3) (hz : 5 * R ≤ ‖z‖) : g z = 0 := by
    have hu := norm_sub_norm_le z (-a)
    rw [sub_neg_eq_add, norm_neg] at hu
    exact annulusKernel_zero hp (by linarith)
  have hd : (fun z ↦ shellSource (2 * R) (z + a)) - (fun z ↦ shellSource R (z + a)) =
      -(Δ g) := by
    funext z
    simp only [Pi.sub_apply, Pi.neg_apply, g, laplacian_translate, annulusKernel_laplacian hp]
  rw [← meshGap_sub, hd]
  exact (meshGap_laplacian hL (by positivity : 0 < 5 * R) (by linarith) hm hn hg hc hs
    (annulusKernel_derivative hp (by decide : 2 ≤ 4) h₂ a)
    (annulusKernel_derivative hp le_rfl h₄ a) x).trans
      (mul_le_mul_of_nonneg_right (annulus_constant hR h₄₀) (meshSquares_nonneg L m n))

theorem dyadic_shell_estimate {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (f : ℝ → ℝ) (hr : 1 ≤ R) (hL : 8 * R ≤ L)
    (hb : ∀ t, R ≤ t → 8 * t ≤ L → L ≤ 16 * t → |f t| ≤ B / t ^ 3 * D)
    (ha : ∀ t, R ≤ t → 16 * t ≤ L → |f (2 * t) - f t| ≤ A / t ^ 3 * D) :
    |f R| ≤ (B + 2 * A) / R ^ 3 * D := by
  have hu (j : ℕ) (t : ℝ) (ht : R ≤ t) (ht' : 8 * t ≤ L) (hj : L ≤ 16 * t * 2 ^ j) :
      |f t| ≤ (B + 2 * A) / t ^ 3 * D := by
    induction j generalizing t with
    | zero =>
      rw [pow_zero, mul_one] at hj
      have hp : 0 < t := by linarith
      exact (hb t ht ht' hj).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) hD)
    | succ j ih =>
      have hp : 0 < t := by linarith
      by_cases hc : L ≤ 16 * t
      · exact (hb t ht ht' hc).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) hD)
      have hd : L ≤ 16 * (2 * t) * 2 ^ j := by
        rw [pow_succ] at hj
        exact hj.trans_eq (by ring)
      have he := ih (2 * t) (by linarith) (by linarith) hd
      rw [← sub_sub_cancel (f (2 * t)) (f t)]
      refine (abs_sub _ _).trans ((add_le_add he (ha t ht (by linarith))).trans ?_)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hD
      field_simp
      linarith
  obtain ⟨j, _, hj⟩ := exists_nat_pow_near (by linarith : 1 ≤ L) (by norm_num : (1 : ℝ) < 2)
  exact hu (j + 1) R le_rfl hL (hj.le.trans (le_mul_of_one_le_left (by positivity) (by linarith)))

theorem meshGap_shell :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L R : ℝ, 64 ≤ L → 1 ≤ R → 8 * R ≤ L →
      ∀ a : R3, ‖a‖ ≤ R → ∀ m n, periodMesh L m ≤ 1 → periodMesh L n ≤ 1 →
      ∀ x, |meshGap L m n (fun z ↦ shellSource R (z + a)) x| ≤
        C / R ^ 3 * meshSquares L m n := by
  obtain ⟨A, hA, ha⟩ := meshGap_annulus
  obtain ⟨B, hB, hb⟩ := meshGap_coarse_shell
  refine ⟨B + 2 * A, by positivity, ?_⟩
  intro L R hL hr hR a hu m n hm hn x
  apply dyadic_shell_estimate hA hB (meshSquares_nonneg L m n)
    (fun t ↦ meshGap L m n (fun z ↦ shellSource t (z + a)) x) hr hR
  · intro t ht ht' he
    exact hb L t (by linarith) ht' he a (hu.trans ht) m n x
  · intro t ht ht'
    exact ha L t hL (hr.trans ht) ht' a (hu.trans ht) m n hm hn x

end SeedCore.V5.B8Delta

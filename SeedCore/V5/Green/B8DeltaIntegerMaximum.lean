import SeedCore.V5.Green.B8DeltaIntegerLap

/-!
Comparison on finite balls of the infinite lattice. The positive
quadratic correction makes the Laplacian strictly negative in the
interior, so a maximum must lie in the outer layer of thickness one.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B8Delta

variable {R A D : ℝ} {m : Z3}

theorem integerBall_max (hR : 0 < R) (u : Z3 → ℝ) :
    ∃ m : Z3, ‖integerPoint m‖ < R ∧ ∀ n : Z3, ‖integerPoint n‖ < R → u n ≤ u m := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * R)
  let s := (Finset.univ.image (integerOffset (k := k))).filter fun m ↦ ‖integerPoint m‖ < R
  have he (m : Z3) (hm : ‖integerPoint m‖ < R) : m ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨integerNode k m, Finset.mem_univ _, ?_⟩, hm⟩
    exact integerOffset_node (by linarith)
  have hn : s.Nonempty := ⟨0, he 0 (by rw [integerPoint_zero, norm_zero]; exact hR)⟩
  obtain ⟨m, hm, hu⟩ := s.exists_max_image u hn
  exact ⟨m, (Finset.mem_filter.mp hm).2, fun n h ↦ hu _ (he n h)⟩

theorem integerLap_at_max {v : Z3 → ℝ}
    (hm : ‖integerPoint m‖ < R)
    (hu : ∀ n : Z3, ‖integerPoint n‖ < R + 1 → v n ≤ v m) :
    0 ≤ integerLap v m := by
  apply Finset.sum_nonneg
  intro a _
  have h₁ := hu (m + integerAxis a) (by
    rw [integerPoint_add_axis]
    exact (norm_add_le _ _).trans_lt (by rw [axes.orthonormal.norm_eq_one]; linarith))
  have h₂ := hu (m - integerAxis a) (by
    rw [integerPoint_sub_axis]
    exact (norm_sub_le _ _).trans_lt (by rw [axes.orthonormal.norm_eq_one]; linarith))
  linarith

theorem integerLap_abs_quadratic (u : Z3 → ℝ) (D : ℝ) (m : Z3) :
    integerLap (fun n ↦ |u n| + D * ‖integerPoint n‖ ^ 2) m ≤ |integerLap u m| - 6 * D := by
  have he : integerLap (fun n ↦ |u n| + D * ‖integerPoint n‖ ^ 2) m =
      integerLap (fun n ↦ |u n|) m + D * integerLap (fun n ↦ ‖integerPoint n‖ ^ 2) m := by
    rw [integerLap, integerLap, integerLap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he, integerLap_square]
  linarith [integerLap_abs_le u m]

theorem integerBall_comparison (hR : 0 < R) (hd : 0 < D) (u : Z3 → ℝ)
    (hu : ∀ n, ‖integerPoint n‖ < R → |integerLap u n| ≤ D)
    (hb : ∀ n, R ≤ ‖integerPoint n‖ → ‖integerPoint n‖ < R + 1 → |u n| ≤ A)
    (m : Z3) (hm : ‖integerPoint m‖ < R + 1) :
    |u m| ≤ A + D * (R + 1) ^ 2 := by
  let v := fun n ↦ |u n| + D * ‖integerPoint n‖ ^ 2
  obtain ⟨n, hn, hv⟩ := integerBall_max (by positivity : 0 < R + 1) v
  have he : R ≤ ‖integerPoint n‖ := by
    by_contra! hi
    have hc := (integerLap_at_max hi hv).trans (integerLap_abs_quadratic u D n)
    linarith [hu n hi]
  exact ((le_add_of_nonneg_right (by positivity : 0 ≤ D * ‖integerPoint m‖ ^ 2)).trans
    (hv m hm)).trans (add_le_add (hb n he hn) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn.le 2) hd.le))

end SeedCore.V5.B8Delta

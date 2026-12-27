import SeedCore.V5.Green.B8DeltaGrid
import SeedCore.V5.Green.B8DeltaLattice
import SeedCore.V5.Green.B8DeltaTaylor

/-!
The SEED stencil and its approximation to the positive Euclidean Laplacian.
Wrapping edges are treated explicitly. On both ends of a wrapping edge
the test vanishes once the interior contains its support.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge InnerProductSpace Laplacian Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

abbrev axes := EuclideanSpace.basisFun (Fin 3) ℝ

variable {k : ℕ} {h R : ℝ} {φ : R3 → ℝ}

theorem grid_after_cases (h : ℝ) (i : Cube k) (a : Fin 3) :
    grid h (after (n := fun _ ↦ k + 1) a i) = grid h i + h • axes a ∨
    (grid h i a = ((k : ℝ) - ↑(k / 2)) * h ∧
     grid h (after (n := fun _ ↦ k + 1) a i) a = -((↑(k / 2) : ℝ) * h)) := by
  by_cases hi : i a = Fin.last k
  · right
    constructor <;> simp [grid_apply, after, hi] <;> ring
  · left
    ext b
    by_cases hab : b = a
    · subst b
      simp [grid_apply, after, Fin.val_add_one, hi, axes]
      ring
    · simp [after, hab, axes]

theorem grid_end_le (k : ℕ) (hh : 0 < h) :
    (↑(k / 2) : ℝ) * h ≤ ((k : ℝ) - ↑(k / 2)) * h := by
  apply mul_le_mul_of_nonneg_right _ hh.le
  rw [le_sub_iff_add_le]
  exact_mod_cast (show k / 2 + k / 2 ≤ k by omega)

theorem test_zero_coord (hs : ∀ x, R ≤ ‖x‖ → φ x = 0)
    (x : R3) (a : Fin 3) (ha : R ≤ x a ∨ x a ≤ -R) : φ x = 0 := by
  apply hs
  refine le_trans ?_ (PiLp.norm_apply_le x a)
  rw [Real.norm_eq_abs]
  rcases ha with ha | ha
  · exact ha.trans (le_abs_self _)
  · linarith [neg_le_abs (x a)]

theorem sample_after (hh : 0 < h) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (i : Cube k) (a : Fin 3) :
    φ (grid h (after (n := fun _ ↦ k + 1) a i)) = φ (grid h i + h • axes a) := by
  rcases grid_after_cases h i a with he | ⟨hl, hr⟩
  · rw [he]
  · rw [test_zero_coord hs _ a (.inr (hr.trans_le (neg_le_neg hL)))]
    symm
    apply test_zero_coord hs _ a
    left
    simp only [PiLp.add_apply, PiLp.smul_apply, hl, axes,
      EuclideanSpace.basisFun_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    linarith [grid_end_le k hh]

theorem sample_before (hh : 0 < h) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (i : Cube k) (a : Fin 3) :
    φ (grid h (before (n := fun _ ↦ k + 1) a i)) = φ (grid h i - h • axes a) := by
  let j := before (n := fun _ ↦ k + 1) a i
  have he : after (n := fun _ ↦ k + 1) a j = i :=
    (translation (n := fun _ ↦ k + 1) a).apply_symm_apply i
  have hu := grid_after_cases h j a
  rw [he] at hu
  change φ (grid h j) = _
  rcases hu with hu | ⟨hl, hr⟩
  · rw [hu, add_sub_cancel_right]
  · rw [test_zero_coord hs _ a (.inl ((hL.trans (grid_end_le k hh)).trans_eq hl.symm))]
    symm
    apply test_zero_coord hs _ a
    right
    simp only [PiLp.sub_apply, PiLp.smul_apply, hr, axes,
      EuclideanSpace.basisFun_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    linarith

/-- SEED positive Laplacian before scaling by the inverse squared mesh. -/
def gridLap (h : ℝ) (φ : R3 → ℝ) (i : Cube k) : ℝ :=
  lap (n := fun _ ↦ k + 1) (φ ∘ grid h) i

theorem gridLap_formula (hh : 0 < h) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (i : Cube k) :
    gridLap h φ i = ∑ a : Fin 3, (2 * φ (grid h i) - φ (grid h i + h • axes a) -
      φ (grid h i - h • axes a)) := by
  unfold gridLap lap divergence
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have he : after (n := fun _ ↦ k + 1) a (before a i) = i :=
    (translation (n := fun _ ↦ k + 1) a).apply_symm_apply i
  simp only [diff, electro, Function.comp_apply, he, sample_after hh hL hs i a,
    sample_before hh hL hs i a]
  ring

def stencilError (h : ℝ) (φ : R3 → ℝ) (i : Cube k) : ℝ :=
  gridLap h φ i + h ^ 2 * Δ φ (grid h i)

theorem stencilError_bound (hh : 0 < h) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : ContDiff ℝ 4 φ)
    {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M) (i : Cube k) :
    |stencilError h φ i| ≤ M * h ^ 4 / 4 := by
  rw [stencilError, gridLap_formula hh hL hs,
    laplacian_eq_iteratedFDeriv_orthonormalBasis φ axes, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, M * h ^ 4 / 12 := Finset.sum_le_sum fun a _ ↦
      centered_taylor_axis hφ hM hh (grid h i) (axes a) (axes.orthonormal.norm_eq_one a)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem stencilError_support (hh : 0 < h) (hh1 : h ≤ 1) (hL : R ≤ (↑(k / 2) : ℝ) * h)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (i : Cube k) (hi : R + 1 ≤ ‖grid h i‖) :
    stencilError h φ i = 0 := by
  have he : φ =ᶠ[𝓝 (grid h i)] (fun _ ↦ 0) := by
    have hu : R < ‖grid h i‖ := by linarith
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hu)] with x hx
    exact hs x (le_of_lt hx)
  have hz : Δ φ (grid h i) = 0 := by simpa using (laplacian_congr_nhds he).eq_of_nhds
  rw [stencilError, gridLap_formula hh hL hs, hz, mul_zero, add_zero]
  apply Finset.sum_eq_zero
  intro a _
  have hn : ‖h • axes a‖ = h := by
    rw [norm_smul, axes.orthonormal.norm_eq_one, Real.norm_eq_abs, abs_of_pos hh, mul_one]
  have h₁ := norm_sub_le (grid h i + h • axes a) (h • axes a)
  have h₂ := norm_add_le (grid h i - h • axes a) (h • axes a)
  rw [add_sub_cancel_right, hn] at h₁
  rw [sub_add_cancel, hn] at h₂
  rw [hs (grid h i) (by linarith), hs (grid h i + h • axes a) (by linarith),
    hs (grid h i - h • axes a) (by linarith)]
  ring

end SeedCore.V5.B8Delta

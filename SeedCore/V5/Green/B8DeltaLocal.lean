import SeedCore.V5.Green.B8DeltaBoxes
import SeedCore.V5.Green.B8DeltaGrid

/-!
Uniform local mass of the normalized SEED potential. The charge can be
anywhere on the torus. Neither the estimate nor the covering argument
requires that the support fit inside a fundamental cube.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R C : ℝ}

/-- The Green function of a unit charge with its mean removed. -/
def pointGreen (k : ℕ) : Cube k → ℝ :=
  chargeGreen (m := k) (center k)

theorem pointGreen_bound (k : ℕ) (i : Cube k) : |pointGreen k i| ≤ 6 :=
  chargeGreen_bound (m := k) (center k) i

/-- Pairing with volume h³ times the potential lapGreen/h. -/
def sampledPotential (k : ℕ) (h : ℝ) (ψ : R3 → ℝ) : ℝ :=
  ∑ i : Cube k, h ^ 3 * (pointGreen k i / h) * ψ (grid h i)

def lowerCorner (k t : ℕ) : Cube k := fun _ ↦ ⟨k / 2 - t, by omega⟩

theorem gridBall_box (hh : 0 < h) {i : Cube k}
    (hi : ‖grid h (lowerCorner k ⌈R / h⌉₊ + i)‖ < R) (a : Fin 3) :
    (i a).val < min k (2 * ⌈R / h⌉₊) + 1 := by
  have hb := grid_coord_bound hh hi a
  have ha := (i a).isLt
  simp only [Pi.add_apply, Fin.val_add_eq_ite, lowerCorner] at hb
  split at hb <;> omega

theorem chargeGreen_gridBall (p : Cube k) (hh : 0 < h) (R : ℝ) :
    (∑ i ∈ gridBall k h R, |chargeGreen (m := k) p i|) ≤
      6 * (2 * (⌈R / h⌉₊ : ℝ) + 1) ^ 2 := by
  let t := min k (2 * ⌈R / h⌉₊)
  let v := lowerCorner k ⌈R / h⌉₊
  let s := Finset.univ.filter fun i : Cube k ↦ ‖grid h (v + i)‖ < R
  have hs : ∀ i ∈ s, ∀ a, (i a).val < t + 1 :=
    fun _ hi a ↦ gridBall_box hh (Finset.mem_filter.mp hi).2 a
  have he : (∑ i ∈ gridBall k h R, |chargeGreen (m := k) p i|) =
      ∑ i ∈ s, |chargeGreen (m := k) p (v + i)| := by
    simp only [gridBall, s, Finset.sum_filter]
    exact (Equiv.sum_comp (Equiv.addLeft v) (fun i ↦
      if ‖grid h i‖ < R then |chargeGreen (m := k) p i| else 0)).symm
  rw [he]
  refine (chargeGreen_box_bound (m := k) p v
    (Nat.succ_pos t) (by dsimp [t]; omega) s hs).trans ?_
  have ht : (t : ℝ) ≤ 2 * (⌈R / h⌉₊ : ℝ) := by exact_mod_cast min_le_right k (2 * ⌈R / h⌉₊)
  push_cast
  gcongr

theorem chargeGreen_local_mass (p : Cube k) (hh : 0 < h) (hR : 0 ≤ R) :
    (∑ i ∈ gridBall k h R, |chargeGreen (m := k) p i|) * h ^ 2 ≤
      6 * (2 * R + 3 * h) ^ 2 := by
  have hb : (⌈R / h⌉₊ : ℝ) * h ≤ R + h := by
    have hu := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg hR hh.le)).le hh.le
    rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hu
  refine (mul_le_mul_of_nonneg_right (chargeGreen_gridBall p hh R)
    (sq_nonneg h)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by norm_num)

/-- A bound for arbitrary arrays supported in a physical ball. -/
theorem chargeGreen_local_bound (p : Cube k) (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    {f : Cube k → ℝ} (hs : ∀ i, R ≤ ‖grid h i‖ → f i = 0)
    (hc : 0 ≤ C) (hb : ∀ i, |f i| ≤ C) :
    |∑ i, chargeGreen (m := k) p i * f i| * h ^ 2 ≤ 6 * (2 * R + 3) ^ 2 * C := by
  have he : (∑ i ∈ gridBall k h R, chargeGreen (m := k) p i * f i) =
      ∑ i, chargeGreen (m := k) p i * f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [hs i (not_lt.mp (mt mem_gridBall.mpr hi)), mul_zero]
  rw [← he]
  calc
    _ ≤ (∑ i ∈ gridBall k h R, |chargeGreen (m := k) p i| * C) * h ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = (∑ i ∈ gridBall k h R, |chargeGreen (m := k) p i|) * h ^ 2 * C :=
      by rw [← Finset.sum_mul, mul_right_comm]
    _ ≤ 6 * (2 * R + 3 * h) ^ 2 * C :=
      mul_le_mul_of_nonneg_right (chargeGreen_local_mass p hh hR) hc
    _ ≤ _ := by
      have hle : 2 * R + 3 * h ≤ 2 * R + 3 := by linarith
      gcongr

theorem pointGreen_local_bound (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    {f : Cube k → ℝ} (hs : ∀ i, R ≤ ‖grid h i‖ → f i = 0)
    (hc : 0 ≤ C) (hb : ∀ i, |f i| ≤ C) :
    |∑ i, pointGreen k i * f i| * h ^ 2 ≤ 6 * (2 * R + 3) ^ 2 * C :=
  chargeGreen_local_bound (center k) hh hh1 hR hs hc hb

theorem sampledPotential_eq (k : ℕ) (hh : 0 < h) (ψ : R3 → ℝ) :
    sampledPotential k h ψ = (∑ i, pointGreen k i * ψ (grid h i)) * h ^ 2 := by
  rw [sampledPotential, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp

theorem sampledPotential_local_bound (k : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    {ψ : R3 → ℝ} (hs : ∀ x, R ≤ ‖x‖ → ψ x = 0)
    (hc : 0 ≤ C) (hb : ∀ x, |ψ x| ≤ C) :
    |sampledPotential k h ψ| ≤ 6 * (2 * R + 3) ^ 2 * C := by
  rw [sampledPotential_eq k hh, abs_mul, abs_of_nonneg (sq_nonneg h)]
  exact pointGreen_local_bound hh hh1 hR (f := fun i : Cube k ↦ ψ (grid h i))
    (fun _ hi ↦ hs _ hi) hc (fun _ ↦ hb _)

theorem sampledPotential_sub (k : ℕ) (h : ℝ) (ψ ξ : R3 → ℝ) :
    sampledPotential k h (fun x ↦ ψ x - ξ x) =
      sampledPotential k h ψ - sampledPotential k h ξ := by
  simp only [sampledPotential, mul_sub, Finset.sum_sub_distrib]

end SeedCore.V5.B8Delta

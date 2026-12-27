import SeedCore.V5.Green.B8DeltaBase

/-!
A centered cube of arbitrary period k+1 with mesh h. Counting the grid points in the support
of the test gives an explicit bound for the removed constant mode.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

abbrev Cube (k : ℕ) := Fin 3 → Fin (k + 1)

def center (k : ℕ) : Cube k := fun _ ↦ ⟨k / 2, by omega⟩

theorem cube_card (k : ℕ) : Fintype.card (Cube k) = (k + 1) ^ 3 := by
  simp [Cube]

variable {k : ℕ} {h R : ℝ}

/-- Location of a vertex in the centered fundamental cube. -/
def grid (h : ℝ) (i : Cube k) : R3 :=
  WithLp.toLp 2 fun a ↦ h * ((i a).val - ((k / 2 : ℕ) : ℝ))

@[simp] theorem grid_apply (h : ℝ) (i : Cube k) (a : Fin 3) :
    grid h i a = h * ((i a).val - ((k / 2 : ℕ) : ℝ)) := rfl

@[simp] theorem grid_center (k : ℕ) (h : ℝ) : grid h (center k) = 0 := by
  ext a
  simp [center]

def gridBall (k : ℕ) (h R : ℝ) : Finset (Cube k) :=
  Finset.univ.filter (fun i ↦ ‖grid h i‖ < R)

@[simp] theorem mem_gridBall {i : Cube k} : i ∈ gridBall k h R ↔ ‖grid h i‖ < R := by
  simp [gridBall]

theorem grid_coord_bound {i : Cube k} (hh : 0 < h) (hi : ‖grid h i‖ < R) (a : Fin 3) :
    k / 2 ≤ (i a).val + ⌈R / h⌉₊ ∧ (i a).val ≤ k / 2 + ⌈R / h⌉₊ := by
  have ha := (PiLp.norm_apply_le (grid h i) a).trans_lt hi
  rw [grid_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at ha
  have hb := ((lt_div_iff₀' hh).mpr ha).trans_le (Nat.le_ceil (R / h))
  rw [abs_lt] at hb
  constructor
  · exact_mod_cast (show ((k / 2 : ℕ) : ℝ) ≤ (i a).val + (⌈R / h⌉₊ : ℝ) by linarith)
  · exact_mod_cast (show ((i a).val : ℝ) ≤ ((k / 2 : ℕ) : ℝ) + (⌈R / h⌉₊ : ℝ) by linarith)

theorem card_gridBall_le (k : ℕ) (hh : 0 < h) (R : ℝ) :
    (gridBall k h R).card ≤ (2 * ⌈R / h⌉₊ + 1) ^ 3 := by
  let m := ⌈R / h⌉₊
  let j : ↥(gridBall k h R) → Cube (2 * m) := fun i a ↦
    ⟨(i.val a).val + m - k / 2, by
      have hb := grid_coord_bound hh (mem_gridBall.mp i.property) a
      dsimp [m]
      omega⟩
  have hj : Function.Injective j := by
    intro i i' he
    apply Subtype.ext
    funext a
    apply Fin.ext
    have hu := congrArg Fin.val (congrFun he a)
    have h₁ := grid_coord_bound hh (mem_gridBall.mp i.property) a
    have h₂ := grid_coord_bound hh (mem_gridBall.mp i'.property) a
    dsimp [j, m] at hu
    omega
  simpa only [Fintype.card_coe, cube_card, m] using Fintype.card_le_of_injective j hj

theorem card_gridBall_mul_cube_le (k : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R) :
    (gridBall k h R).card * h ^ 3 ≤ (2 * R + 3) ^ 3 := by
  have hc : ((gridBall k h R).card : ℝ) ≤ (2 * (⌈R / h⌉₊ : ℝ) + 1) ^ 3 :=
    by exact_mod_cast card_gridBall_le k hh R
  have hb : (⌈R / h⌉₊ : ℝ) * h ≤ R + h := by
    have hu := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg hR hh.le)).le hh.le
    rwa [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hu
  calc
    _ ≤ (2 * (⌈R / h⌉₊ : ℝ) + 1) ^ 3 * h ^ 3 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((2 * (⌈R / h⌉₊ : ℝ) + 1) * h) ^ 3 := (mul_pow _ _ _).symm
    _ ≤ _ := by
      have hd : (2 * (⌈R / h⌉₊ : ℝ) + 1) * h ≤ 2 * R + 3 := by linarith
      exact pow_le_pow_left₀ (by positivity) hd _

variable {F : Type*} [NormedAddCommGroup F]

theorem norm_grid_sum_le (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    {f : Cube k → F} (hs : ∀ i, R ≤ ‖grid h i‖ → f i = 0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ i, ‖f i‖ ≤ C) :
    ‖∑ i, f i‖ * h ^ 3 ≤ (2 * R + 3) ^ 3 * C := by
  have he : (∑ i ∈ gridBall k h R, f i) = ∑ i, f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      hs i (not_lt.mp (mt mem_gridBall.mpr hi))
  rw [← he]
  calc
    _ ≤ (∑ _i ∈ gridBall k h R, C) * h ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hb i)
    _ = (gridBall k h R).card * h ^ 3 * C := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_gridBall_mul_cube_le k hh hh1 hR) hc

/-- An explicit finite-volume bound for the sampled mean of a compact test. -/
theorem grid_mean_bound (k : ℕ) (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    {φ : R3 → ℝ} (hs : ∀ x, R ≤ ‖x‖ → φ x = 0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, ‖φ x‖ ≤ C) :
    |(∑ i : Cube k, φ (grid h i)) / Fintype.card (Cube k)| ≤
      ((2 * R + 3) ^ 3 * C) / ((((k : ℝ) + 1) * h) ^ 3) := by
  have hm := norm_grid_sum_le hh hh1 hR (f := fun i : Cube k ↦ φ (grid h i))
    (fun i hi ↦ hs _ hi) hc (fun i ↦ hb _)
  rw [Real.norm_eq_abs] at hm
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Cube k))), cube_card]
  push_cast
  rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 3)

theorem compact_test_bound {φ : R3 → F} (hc : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → φ x = 0 := by
  have hK : IsCompact (tsupport φ) := hc
  obtain ⟨R, hp, hR⟩ := hK.isBounded.exists_pos_norm_lt
  exact ⟨R, hp, fun x hx ↦ image_eq_zero_of_notMem_tsupport
    (fun hi ↦ (hR x hi).not_ge hx)⟩

theorem half_width_tendsto {α : Type*} {l : Filter α} {K : α → ℕ} {d : α → ℝ}
    (hd : Tendsto d l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (K j : ℝ) * d j) l atTop) :
    Tendsto (fun j ↦ (↑(K j / 2) : ℝ) * d j) l atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    (hd.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos),
    hL.eventually (eventually_ge_atTop (2 * b + 1))] with j hj hj' hkj
  change 0 < d j at hj
  change d j ≤ 1 at hj'
  change 2 * b + 1 ≤ (K j : ℝ) * d j at hkj
  have he : (K j : ℝ) ≤ 2 * (↑(K j / 2) : ℝ) + 1 := by
    exact_mod_cast (show K j ≤ 2 * (K j / 2) + 1 by omega)
  linarith [mul_le_mul_of_nonneg_right he hj.le]

end SeedCore.V5.B8Delta

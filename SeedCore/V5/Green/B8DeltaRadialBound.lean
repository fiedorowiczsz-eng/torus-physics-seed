import SeedCore.V5.Green.B8DeltaOscillation
import SeedCore.V5.Green.B8DeltaBoxAverage

/-!
A uniform inverse-distance bound on the entire finite torus. An average
over a nearby box is small by the mass estimate. Its oscillation is small
by the inverse-square field estimate. The two bounds have the same order.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {k t : ℕ}

theorem pointGreen_box_oscillation (i : Cube k) {b : Fin 3} (ht : 32 ≤ (t : ℝ))
    (hk : t ≤ k / 2) (hb : 3 * (t : ℝ) ≤ |grid 1 i b|) (j : Cube k)
    (hj : boxMass k t j ≠ 0) :
    |pointGreen k i - pointGreen k (nearbyCorner t i + j)| ≤ 6 * fieldConstant / (t : ℝ) := by
  let L := fieldConstant / (t : ℝ) ^ 2
  have hp : 0 < (t : ℝ) := by linarith
  have hL : 0 ≤ L := div_nonneg fieldConstant_pos.le (sq_nonneg _)
  have he (v : Cube k) (hv : inWindow (grid 1 i) t 1 v) (a : Fin 3) :
      |pointGreen k v - pointGreen k (after (n := side k) a v)| ≤ L * 1 := by
    have hu := abs_sub_le (grid 1 i b) (grid 1 v b) 0
    rw [sub_zero, sub_zero, abs_sub_comm (grid 1 i b)] at hu
    have h₁ : (t : ℝ) + 1 ≤ |grid 1 v b| := by linarith [hv b]
    have h₂ := field_interior ht (by exact_mod_cast hk : (t : ℝ) ≤ (↑(k / 2) : ℝ)) h₁ a
    rw [electro, abs_neg, abs_sub_comm] at h₂
    rw [mul_one]
    exact h₂
  have hi : inWindow (grid 1 i) t 1 i := fun a ↦ by rw [sub_self, abs_zero]; exact hp.le
  have hw : inWindow (grid 1 i) t 1 (nearbyCorner t i + j) :=
    nearbyCorner_bound (by omega) i j hj
  refine (window_oscillation one_pos hL (pointGreen k) he hi hw).trans_eq ?_
  unfold L
  field_simp

theorem exists_large_coord (x : R3) : ∃ b, ‖x‖ ≤ 2 * |x b| := by
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image (fun a ↦ |x a|) Finset.univ_nonempty
  have he : ‖x‖ ^ 2 ≤ 3 * |x b| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _a : Fin 3, |x b| ^ 2 := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb a ha) 2
      _ = _ := by simp [nsmul_eq_mul]
  exact ⟨b, by nlinarith [abs_nonneg (x b)]⟩

/-- An absolute constant, independent of both period and mesh. -/
def greenConstant := 1200 + 8 * (6 + 6 * fieldConstant)

theorem greenConstant_pos : 0 < greenConstant := by
  have hp := fieldConstant_pos
  unfold greenConstant
  positivity

theorem pointGreen_radial_bound (k : ℕ) (i : Cube k) :
    |pointGreen k i| * (‖grid 1 i‖ + 2) ≤ greenConstant := by
  obtain ⟨b, hb⟩ := exists_large_coord (grid 1 i)
  let t := ⌊|grid 1 i b| / 3⌋₊
  have ht : 3 * (t : ℝ) ≤ |grid 1 i b| :=
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp (Nat.floor_le (by positivity))
  have hs : |grid 1 i b| / 3 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp := fieldConstant_pos
  by_cases hu : 32 ≤ (t : ℝ)
  · have hk : t ≤ k / 2 := by
      have hcoord : |grid 1 i b| ≤ (k : ℝ) := by
        have h₁ : ((i b).val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (i b).isLt
        have h₂ : (↑(k / 2) : ℝ) ≤ k := by exact_mod_cast (show k / 2 ≤ k by omega)
        rw [grid_apply, abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i b).val,
          Nat.cast_nonneg (α := ℝ) (k / 2)]
      have h₃ : 3 * t ≤ k := by exact_mod_cast ht.trans hcoord
      omega
    have ht' : 1 ≤ t := by exact_mod_cast (show (1 : ℝ) ≤ t by linarith)
    have hG : |pointGreen k i| ≤ 6 / (t : ℝ) + 6 * fieldConstant / (t : ℝ) :=
      chargeGreen_nearby_average ht' (by omega : t ≤ k + 1) (center k) i
        (pointGreen_box_oscillation i hu hk ht)
    have hrad : ‖grid 1 i‖ + 2 ≤ 8 * (t : ℝ) := by linarith
    refine (mul_le_mul hG hrad (by positivity) (by positivity)).trans ?_
    rw [← add_div, mul_left_comm, div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by norm_num)
  · have hrad : ‖grid 1 i‖ + 2 ≤ 200 := by linarith
    exact (mul_le_mul (pointGreen_bound k i) hrad (by positivity) (by norm_num)).trans
      (by unfold greenConstant; linarith)

/-- In physical coordinates this also controls the singular cell. -/
theorem scaledGreen_radial_bound {h : ℝ} (hh : 0 < h) (i : Cube k) :
    |scaledGreen h i| * (‖grid h i‖ + 2 * h) ≤ greenConstant := by
  have he : grid h i = h • grid 1 i := by ext a; exact grid_rescale h i a
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hh, scaledGreen, abs_div, abs_of_pos hh,
    show h * ‖grid 1 i‖ + 2 * h = (‖grid 1 i‖ + 2) * h by ring,
    mul_comm _ h, ← mul_assoc, div_mul_cancel₀ _ hh.ne']
  exact pointGreen_radial_bound k i

end SeedCore.V5.B8Delta

import SeedCore.V5.Green.B8DeltaPointDefect
import SeedCore.V5.Green.B8DeltaWeightedGreen

/-!
The fourth-power sums are bounded independently of the number of grid
sites. Thus the centered defect produces a first-order inverse-square
error for the periodic point source, even at the central grid site.
-/

set_option autoImplicit false

noncomputable section

open Real

namespace SeedCore.V5.B8Delta

variable {h : ℝ} {k : ℕ}

theorem mixed_weight_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : ℝ) :
    (x + x ^ 2 / y) * (h ^ 4 / x ^ 5) ≤ 2 * (h ^ 4 / x ^ 4) + h ^ 4 / y ^ 4 := by
  have he : h ^ 4 / (x ^ 3 * y) ≤ h ^ 4 / x ^ 4 + h ^ 4 / y ^ 4 := by
    rcases le_total x y with he | he
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [pow_succ x 3]
      gcongr
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [pow_succ y 3]
      gcongr
  rw [show (x + x ^ 2 / y) * (h ^ 4 / x ^ 5) =
    h ^ 4 / x ^ 4 + h ^ 4 / (x ^ 3 * y) by field_simp]
  linarith

theorem pointDefect_product {B : ℝ} (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1)
    (hs : h ≤ 1 / 8) (p i : Cube k) (hb : 0 ≤ B)
    (he : |pointDefect h i| ≤ B * h ^ 4 / siteRadius h i ^ 5) :
    |(chargeGreen (m := k) p i - chargeGreen (m := k) p (center k)) * pointDefect h i| *
      siteRadius h p ^ 2 ≤
        changeConstant * h * B * (2 * siteWeight h i + siteWeight h (displacement p i)) := by
  have hc := changeConstant_pos
  have hi := siteRadius_pos hh i
  have hd := siteRadius_pos hh (displacement p i)
  rw [abs_mul, mul_right_comm]
  refine (mul_le_mul (chargeGreen_weighted_change hh hw hs p i) he
    (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_weight_bound hi hd h)
    (by positivity : 0 ≤ changeConstant * h * B))
  exact le_of_eq (by ring)

theorem centered_point_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ((k : ℝ) + 1) * h = 1 → h ≤ 1 / 8 →
      ∀ p : Cube k,
        |periodicGreen 1 (grid h p) - gridMean k h (periodicGreen 1) - scaledGreen h p| ≤
          C * h / siteRadius h p ^ 2 := by
  obtain ⟨B, hb, hB⟩ := pointDefect_bound
  have hc := changeConstant_pos
  refine ⟨changeConstant * B * (432 * π), by positivity, ?_⟩
  intro k h hh hw hs p
  have hp := siteRadius_pos hh p
  rw [le_div_iff₀ (by positivity), pointDefect_identity hh hw]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun i _ ↦
    pointDefect_product hh hw hs p i hb (hB k h hh hw hs i))).trans ?_
  have he : ∑ i : Cube k, siteWeight h (displacement p i) = ∑ i : Cube k, siteWeight h i :=
    Equiv.sum_comp (Equiv.addLeft (center k - p)) (siteWeight h)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, he]
  calc
    _ ≤ changeConstant * h * B * (432 * π) :=
      mul_le_mul_of_nonneg_left (by linarith [siteWeight_sum hh k]) (by positivity)
    _ = _ := by ring

end SeedCore.V5.B8Delta

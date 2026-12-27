import SeedCore.V5.Green.B8DeltaUnitRegular
import SeedCore.V5.Green.B8DeltaGridPole

/-!
The periodic sampled potential has a stencil source of mass exactly 1/h
once the constant background is removed. Subtract the point potential
at the pole before testing this source to exploit the mass identity.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {h : ℝ} {k : ℕ}

def pointDefect (h : ℝ) (i : Cube k) := gridLap h (periodicGreen 1) i + h ^ 2

theorem unit_siteRadius_le (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1)
    (hs : h ≤ 1 / 8) (i : Cube k) : siteRadius h i ≤ 2 := by
  unfold siteRadius
  linarith [unit_grid_norm hh hw i]

theorem pointDefect_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ((k : ℝ) + 1) * h = 1 → h ≤ 1 / 8 →
      ∀ i : Cube k, |pointDefect h i| ≤ B * h ^ 4 / siteRadius h i ^ 5 := by
  obtain ⟨A, ha, hA⟩ := freeStencil_green_grid
  obtain ⟨M, hm, hM⟩ := fourth_derivative_bound unitRegular_contDiff unitRegular_compact
  refine ⟨A + 8 * M, by positivity, ?_⟩
  intro k h hh hw hs i
  have ht := freeStencil_taylor hh unitRegular_contDiff hM (grid h i)
  have he := unit_grid_near hh hw hs (i := i) (x := grid h i) (by simpa using hh.le)
  rw [unitRegular_laplacian he, mul_one] at ht
  have hp := siteRadius_pos hh i
  rw [pointDefect, periodicGreen_unit_stencil hh hw hs, add_assoc,
    add_mul, add_div]
  refine (abs_add_le _ _).trans (add_le_add (hA h hh k i) (ht.trans ?_))
  calc
    _ = 8 * M * h ^ 4 / (2 : ℝ) ^ 5 := by ring
    _ ≤ _ := by gcongr; exact unit_siteRadius_le hh hw hs i

theorem pointDefect_mass (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1) :
    ∑ i : Cube k, pointDefect h i = 1 / h := by
  simp only [pointDefect, gridLap, Finset.sum_add_distrib, lap_sum_zero, zero_add,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cube_card, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]
  rw [eq_div_iff hh.ne', mul_assoc, ← pow_succ, ← mul_pow, hw, one_pow]

theorem pointDefect_identity (hh : 0 < h) (hw : ((k : ℝ) + 1) * h = 1) (p : Cube k) :
    periodicGreen 1 (grid h p) - gridMean k h (periodicGreen 1) - scaledGreen h p =
      ∑ i : Cube k, (chargeGreen (m := k) p i - chargeGreen (m := k) p (center k)) *
        pointDefect h i := by
  have he : (∑ i : Cube k, chargeGreen (m := k) p i * gridLap h (periodicGreen 1) i) =
      periodicGreen 1 (grid h p) - gridMean k h (periodicGreen 1) := by
    have hu := latticePair_neutralPoint (n := side k) one_pos p (periodicGreen 1 ∘ grid h)
    simpa only [latticePair, chargeGreen, gridLap, gridMean, one_pow,
      div_one, one_mul, Function.comp_apply] using! hu
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, pointDefect_mass hh hw]
  rw [chargeGreen_symm (m := k) p (center k)]
  simp only [pointDefect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, he,
    chargeGreen_zero_mean, zero_mul, add_zero, scaledGreen, pointGreen, mul_one_div]

end SeedCore.V5.B8Delta

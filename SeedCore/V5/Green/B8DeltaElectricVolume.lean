import SeedCore.V5.Green.B8DeltaElectricInfinite

/-!
Physical units for the SEED electric field. The finite-volume correction
is linear in the edge midpoint and independent of the Coulomb self term.
The continuum and volume errors are estimated separately.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Real

namespace SeedCore.V5.B8Delta

theorem electricLink_volume_expansion :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p q : Cube k, ∀ a : Fin 3,
      let L := width k * h
      let r := separation h p q
      r < L / 16 →
      |electricLink h p q a - axisDrop a (dipoleOffset p q) / h ^ 2 +
        edgeMid h p q a a / (3 * L ^ 3)| ≤ B * (r + h) ^ 3 / L ^ 5 := by
  obtain ⟨B, hb, hB⟩ := finiteEdge_volume_expansion
  refine ⟨B, hb, ?_⟩
  intro k h hh p q a L r hr
  have hp := width_pos k
  have he : r = h * ‖integerPoint (dipoleOffset p q)‖ := separation_eq hh p q
  have hn : ‖integerPoint (dipoleOffset p q)‖ < width k / 16 := by
    apply (mul_lt_mul_iff_right₀ hh).mp
    rw [← he, ← mul_div_assoc, mul_comm h]
    exact hr
  have ht := div_le_div_of_nonneg_right (hB k (dipoleOffset p q) hn a) (sq_nonneg h)
  rw [← abs_of_nonneg (sq_nonneg h), ← abs_div, abs_of_nonneg (sq_nonneg h)] at ht
  rw [electricLink_eq, edgeMid_eq, PiLp.smul_apply, smul_eq_mul, integerMid_apply, he]
  unfold L
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · congr 1
    field_simp
  · rw [show h * ‖integerPoint (dipoleOffset p q)‖ + h =
        h * (‖integerPoint (dipoleOffset p q)‖ + 1) by ring]
    field_simp

theorem electricLink_coulomb_expansion :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p q : Cube k, ∀ a : Fin 3,
      let L := width k * h
      let r := separation h p q
      let z := edgeMid h p q a
      r < L / 16 →
      |electro (n := side k) (lapGreen (neutralPoint p)) a q / h ^ 2 -
        z a / (4 * π * ‖z‖ ^ 3) + z a / (3 * L ^ 3)| ≤
        C * h ^ 2 / (r + h) ^ 4 + B * (r + h) ^ 3 / L ^ 5 := by
  obtain ⟨B, hb, hB⟩ := electricLink_volume_expansion
  obtain ⟨C, hc, hC⟩ := axisDrop_scaled_bound
  refine ⟨C, B, hc, hb, ?_⟩
  intro k h hh p q a L r z hr
  have he := hC k h hh p q a
  rw [coulombField_apply] at he
  have ht := (abs_add_le _ _).trans (add_le_add he (hB k h hh p q a hr))
  refine le_trans (le_of_eq ?_) ht
  congr 1
  unfold z L electricLink
  abel

theorem electricLink_coulomb_bound :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ p q : Cube k, ∀ a : Fin 3,
      let L := width k * h
      let r := separation h p q
      r < L / 16 →
      |electricLink h p q a - coulombField (edgeMid h p q a) a| ≤
        C * h ^ 2 / (r + h) ^ 4 + D * (r + h) / L ^ 3 := by
  obtain ⟨C, B, hc, hb, hu⟩ := electricLink_coulomb_expansion
  refine ⟨C, 4 * B + 1 / 3, hc, by positivity, ?_⟩
  intro k h hh p q a L r hr
  have hp : 0 < L := mul_pos (width_pos k) hh
  have hn : 0 ≤ r := norm_nonneg _
  have hs : h ≤ L := le_mul_of_one_le_left hh.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hz : |edgeMid h p q a a / (3 * L ^ 3)| ≤ (1 / 3) * (r + h) / L ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 3 * L ^ 3), ← Real.norm_eq_abs]
    refine (div_le_div_of_nonneg_right ((PiLp.norm_apply_le _ _).trans (edgeMid_norm hh p q a).2)
      (by positivity : 0 ≤ 3 * L ^ 3)).trans_eq ?_
    unfold r
    ring
  have hv : B * (r + h) ^ 3 / L ^ 5 ≤ 4 * B * (r + h) / L ^ 3 := by
    calc
      _ = B * (r + h) * (r + h) ^ 2 / L ^ 5 := by ring
      _ ≤ B * (r + h) * (2 * L) ^ 2 / L ^ 5 := by gcongr; linarith
      _ = _ := by field_simp; ring
  have he := hu k h hh p q a hr
  change |electricLink h p q a - edgeMid h p q a a / (4 * π * ‖edgeMid h p q a‖ ^ 3) +
    edgeMid h p q a a / (3 * L ^ 3)| ≤ C * h ^ 2 / (r + h) ^ 4 + B * (r + h) ^ 3 / L ^ 5 at he
  rw [coulombField_apply]
  have ht := (abs_sub _ _).trans (add_le_add (he.trans (add_le_add le_rfl hv)) hz)
  rw [add_sub_cancel_right] at ht
  exact ht.trans_eq (by ring)

end SeedCore.V5.B8Delta

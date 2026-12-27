import SeedCore.V5.Green.B8DeltaDipoleVolume

/-!
For displacements small relative to the period, the leading volume
correction is exact even when the mesh is fixed or the physical
separation tends to zero. The reference energy uses the same mesh.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

theorem dipoleEnergy_relative_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → ∀ Q : ℝ, ∀ p q : Cube k,
      let L := width k * h
      let r := separation h p q
      0 < r → r < L / 8 →
      |L ^ 3 / r ^ 2 * (dipoleEnergy (m := k) h Q p q -
        infiniteDipole h Q (dipoleOffset p q)) + Q ^ 2 / 6| ≤ Q ^ 2 * B * (r / L) ^ 2 := by
  obtain ⟨B, hb, hB⟩ := dipoleEnergy_volume_expansion
  refine ⟨B, hb, ?_⟩
  intro k h hh Q p q L r hr hx
  have hp : 0 < L := mul_pos (width_pos k) hh
  have he : |dipoleEnergy (m := k) h Q p q - infiniteDipole h Q (dipoleOffset p q) +
      Q ^ 2 * r ^ 2 / (6 * L ^ 3)| ≤ Q ^ 2 * B * r ^ 4 / L ^ 5 := hB k h hh Q p q hx
  have ht := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L ^ 3 / r ^ 2)
  rw [← abs_of_nonneg (by positivity : 0 ≤ L ^ 3 / r ^ 2), ← abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ L ^ 3 / r ^ 2)] at ht
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · congr 1
    field_simp
  · field_simp

theorem dipoleEnergy_volume_correction {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ}
    (Q : ℝ) (p q : ∀ j, Cube (k j)) (hh : ∀ᶠ j in l, 0 < h j)
    (hr : ∀ᶠ j in l, 0 < separation (h j) (p j) (q j))
    (hs : Tendsto (fun j ↦ separation (h j) (p j) (q j) / (width (k j) * h j)) l (𝓝 0)) :
    Tendsto (fun j ↦ (width (k j) * h j) ^ 3 / separation (h j) (p j) (q j) ^ 2 *
      (dipoleEnergy (m := k j) (h j) Q (p j) (q j) -
        infiniteDipole (h j) Q (dipoleOffset (p j) (q j)))) l (𝓝 (-(Q ^ 2) / 6)) := by
  obtain ⟨B, _, hB⟩ := dipoleEnergy_relative_bound
  have hu := (hs.pow 2).const_mul (Q ^ 2 * B)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at hu
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hh, hr, hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hu.eventually (gt_mem_nhds hε)] with j hj h₁ h₂ h₃
  have hp := mul_pos (width_pos (k j)) hj
  have hx : separation (h j) (p j) (q j) < width (k j) * h j / 8 := by
    change separation (h j) (p j) (q j) / (width (k j) * h j) < 1 / 8 at h₂
    exact ((div_lt_iff₀ hp).mp h₂).trans_eq (by ring)
  rw [Real.dist_eq, neg_div, sub_neg_eq_add]
  exact (hB (k j) (h j) hj Q (p j) (q j) h₁ hx).trans_lt h₃

end SeedCore.V5.B8Delta

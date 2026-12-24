import SeedCore.Spine
import Mathlib.Tactic.FinCases

/-!
# SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge — Kondensacja wyspy `SEED-0.4` (Zegar 60 CRT + Mapa Zwrotu)

Realizuje część kierunku **P4 (`DIR_4_SEED04_CONDENSATION_PROMOTE`)** dla wysp `SEED-0.4-Ziarno`,
`SEED-0.4-Torus`, `SEED-0.2.1-Core` oraz `AudytSeed`:
1. Definiuje kanoniczne przekształcenie zwrotu Joukowskiego `turnMap z = z + z⁻¹` bez lokalnych cieni,
   spajając je z obrotem Ziarna `L0_Seed.rot`.
2. Konstruuje 3 ortogonalne projektory idempotentne (`beam3, beam4, beam5`) z pierścienia
   `SeedCore.L1_Clock12_60.crt60RingEquiv : ZMod 60 ≃+* ZMod 3 × ZMod 4 × ZMod 5`
   i dowodzi ich atomowej ortogonalności oraz rozkładu jedności `beam3 + beam4 + beam5 = 1`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge

open SeedCore

/-- Kanoniczna mapa zwrotu `T(z) = z + z⁻¹` z klastrów `SEED-0.4 / TurnTriangle`. -/
def turnMap (z : ℂ) : ℂ :=
  z + z⁻¹

theorem turnMap_inv (z : ℂ) : turnMap z⁻¹ = turnMap z := by
  unfold turnMap
  rw [inv_inv, add_comm]

/-- **Charakteryzacja równości zwrotów (`TurnTriangle.equal`):** `T(u) = T(v) ↔ u = v ∨ u * v = 1`. -/
theorem turnMap_eq_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    turnMap u = turnMap v ↔ u = v ∨ u * v = 1 := by
  unfold turnMap
  constructor
  · intro h
    have hmul : (u - v) * (u * v - 1) = 0 := by
      have hclear : (u + u⁻¹) * (u * v) = (v + v⁻¹) * (u * v) := congrArg (fun x => x * (u * v)) h
      field_simp [hu, hv] at hclear
      linear_combination hclear
    rcases mul_eq_zero.mp hmul with huv | huv1
    · exact Or.inl (sub_eq_zero.mp huv)
    · exact Or.inr (sub_eq_zero.mp huv1)
  · intro h
    rcases h with rfl | h1
    · rfl
    · have huinv : u⁻¹ = v := by
        calc
          u⁻¹ = u⁻¹ * 1 := (mul_one _).symm
          _ = u⁻¹ * (u * v) := by rw [h1]
          _ = (u⁻¹ * u) * v := by ring
          _ = 1 * v := by rw [inv_mul_cancel₀ hu]
          _ = v := one_mul v
      have hvinv : v⁻¹ = u := by
        calc
          v⁻¹ = 1 * v⁻¹ := (one_mul _).symm
          _ = (u * v) * v⁻¹ := by rw [h1]
          _ = u * (v * v⁻¹) := by ring
          _ = u * 1 := by rw [mul_inv_cancel₀ hv]
          _ = u := mul_one u
      rw [huinv, hvinv, add_comm]

/-- **Most `turnMap ↔ L0_Seed.rot`:** na kole jednostkowym Ziarna mapa zwrotu wyznacza dokładnie `2 cos θ`. -/
theorem turnMap_seed_rot (θ : ℝ) :
    turnMap (L0_Seed.rot θ) = (2 * Real.cos θ : ℝ) := by
  have hprod : L0_Seed.rot θ * L0_Seed.rot (-θ) = 1 := by
    unfold L0_Seed.rot
    apply Complex.ext
    · simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im,
        mul_neg, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
      have ht := Real.cos_sq_add_sin_sq θ
      linear_combination ht
    · simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.neg_re, Complex.neg_im,
        mul_neg, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
      ring
  have hne : L0_Seed.rot θ ≠ 0 := fun hz => by
    rw [hz, zero_mul] at hprod
    exact zero_ne_one hprod
  have hinv : (L0_Seed.rot θ)⁻¹ = L0_Seed.rot (-θ) := by
    calc
      (L0_Seed.rot θ)⁻¹ = (L0_Seed.rot θ)⁻¹ * 1 := (mul_one _).symm
      _ = (L0_Seed.rot θ)⁻¹ * (L0_Seed.rot θ * L0_Seed.rot (-θ)) := by rw [hprod]
      _ = ((L0_Seed.rot θ)⁻¹ * L0_Seed.rot θ) * L0_Seed.rot (-θ) := by ring
      _ = L0_Seed.rot (-θ) := by rw [inv_mul_cancel₀ hne, one_mul]
  unfold turnMap
  rw [hinv]
  unfold L0_Seed.rot
  apply Complex.ext
  · simp [Real.cos_neg]; ring
  · simp [Real.sin_neg]

/-- Pierwsza wiązka idempotentna zegara `ZMod 60` (`mod 3 = 1`, `mod 4 = 0`, `mod 5 = 0`). -/
def beam3 : ZMod 60 := L1_Clock12_60.crt60RingEquiv.symm (1, 0, 0)
/-- Druga wiązka idempotentna zegara `ZMod 60` (`mod 3 = 0`, `mod 4 = 1`, `mod 5 = 0`). -/
def beam4 : ZMod 60 := L1_Clock12_60.crt60RingEquiv.symm (0, 1, 0)
/-- Trzecia wiązka idempotentna zegara `ZMod 60` (`mod 3 = 0`, `mod 4 = 0`, `mod 5 = 1`). -/
def beam5 : ZMod 60 := L1_Clock12_60.crt60RingEquiv.symm (0, 0, 1)

theorem beam3_idempotent : beam3 * beam3 = beam3 := by
  apply L1_Clock12_60.crt60RingEquiv.injective
  rw [map_mul]
  unfold beam3
  rw [L1_Clock12_60.crt60RingEquiv.apply_symm_apply]
  decide

theorem beam3_beam4_orthogonal : beam3 * beam4 = 0 := by
  apply L1_Clock12_60.crt60RingEquiv.injective
  rw [map_mul, map_zero]
  unfold beam3 beam4
  rw [L1_Clock12_60.crt60RingEquiv.apply_symm_apply, L1_Clock12_60.crt60RingEquiv.apply_symm_apply]
  decide

theorem beam4_beam5_orthogonal : beam4 * beam5 = 0 := by
  apply L1_Clock12_60.crt60RingEquiv.injective
  rw [map_mul, map_zero]
  unfold beam4 beam5
  rw [L1_Clock12_60.crt60RingEquiv.apply_symm_apply, L1_Clock12_60.crt60RingEquiv.apply_symm_apply]
  decide

/-- Rozkład jedności zegara 60 na trzy niezależne rejestry CRT (`beam3 + beam4 + beam5 = 1`). -/
theorem beams_partition_unity : beam3 + beam4 + beam5 = 1 := by
  apply L1_Clock12_60.crt60RingEquiv.injective
  rw [map_add, map_add, map_one]
  unfold beam3 beam4 beam5
  rw [L1_Clock12_60.crt60RingEquiv.apply_symm_apply, L1_Clock12_60.crt60RingEquiv.apply_symm_apply,
    L1_Clock12_60.crt60RingEquiv.apply_symm_apply]
  decide

theorem rot_eq_exp (a : ℝ) : L0_Seed.rot a = Complex.exp (a * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold L0_Seed.rot
  ring

theorem norm_two (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem dial_formula (a : ℝ) (j : ℕ) :
    L0_Seed.blochC ((L0_Seed.Q a)^[j] (1,0)) = (L0_Seed.rot a ^ 2) ^ j := by
  induction j with
  | zero => simp [L0_Seed.blochC]
  | succ j ih =>
    rw [Function.iterate_succ_apply', L0_Seed.Q_advances_blochC, ih, pow_succ' (L0_Seed.rot a ^ 2) j]

theorem cayley_reversible (a : ℝ) (u : L0_Seed.SeedPair) :
    L0_Seed.cayleyQ (-a) (L0_Seed.cayleyQ a u) = u := by
  have hd : (1:ℂ) + (a:ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + a ^ 2).ne'
  apply Prod.ext <;> simp only [L0_Seed.cayleyQ, neg_sq] <;> push_cast <;> field_simp [hd]
  · linear_combination -4 * (a:ℂ)^2 * u.1 * Complex.I_sq
  · linear_combination -4 * (a:ℂ)^2 * u.2 * Complex.I_sq

theorem beam4_idempotent : beam4 * beam4 = beam4 := by
  apply L1_Clock12_60.crt60RingEquiv.injective
  rw [map_mul, beam4, L1_Clock12_60.crt60RingEquiv.apply_symm_apply]
  decide

theorem beam5_idempotent : beam5 * beam5 = beam5 := by
  apply L1_Clock12_60.crt60RingEquiv.injective
  rw [map_mul, beam5, L1_Clock12_60.crt60RingEquiv.apply_symm_apply]
  decide

theorem beam3_beam5_orthogonal : beam3 * beam5 = 0 := by
  apply L1_Clock12_60.crt60RingEquiv.injective
  rw [map_mul, map_zero, beam3, beam5, L1_Clock12_60.crt60RingEquiv.apply_symm_apply,
    L1_Clock12_60.crt60RingEquiv.apply_symm_apply]
  decide

end SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge

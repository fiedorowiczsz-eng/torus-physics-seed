import SeedCore.V5.Hydrogen.B6SpinKernel
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.LinearCombination

/-! # Pełne centrum SU(2) i jego iloczynu -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin
open Complex (I)

/-- Element wymieniający oba kierunki bazowe z jednym znakiem minus. -/
def quarterTurn : SU2 :=
  ⟨!![0, 1; -1, 0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose]
    constructor
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [det_fin_two]⟩

/-- Przeciwne fazy na kierunkach bazowych. -/
def quarterPhase : SU2 :=
  ⟨!![I, 0; 0, -I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose]
    constructor
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [det_fin_two]⟩

theorem su_center_iff (g : SU2) :
    g ∈ Subgroup.center SU2 ↔ g = 1 ∨ g = centralNeg := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have ht : quarterTurn.val * g.val = g.val * quarterTurn.val :=
      congrArg Subtype.val (h quarterTurn)
    have hp : quarterPhase.val * g.val = g.val * quarterPhase.val :=
      congrArg Subtype.val (h quarterPhase)
    have he := congrArg (fun M : Spin 1 => M 0 1) ht
    have hf := congrArg (fun M : Spin 1 => M 0 0) ht
    have hh := congrArg (fun M : Spin 1 => M 0 1) hp
    simp [quarterTurn, quarterPhase, spin_one_mul] at he hf hh
    have h₀₁ : g.val 0 1 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) Complex.I_ne_zero)
      linear_combination hh
    have h₁₀ : g.val 1 0 = 0 := by simpa [h₀₁] using hf
    apply su_scalar_cases g (g.val 0 0)
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, h₀₁, h₁₀, he]
  · rintro (rfl | rfl) x
    · rw [mul_one, one_mul]
    · exact (centralNeg_commute x).eq.symm

theorem pair_center_iff (p : SU2 × SU2) :
    p ∈ Subgroup.center (SU2 × SU2) ↔
      (p.1 = 1 ∨ p.1 = centralNeg) ∧ (p.2 = 1 ∨ p.2 = centralNeg) := by
  rw [Subgroup.center_prod, ← su_center_iff, ← su_center_iff]
  rfl

end SeedCore.V5.B6Spin
end

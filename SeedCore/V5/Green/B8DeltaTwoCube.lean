import SeedCore.V5.Green.B8DeltaEnergy

/-!
Independent evaluation of the Green kernel on the even torus of side two.
Clearing a common denominator of 192 reduces the eight Poisson equations
and the normalization to finite integer identities.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

def twoCubeEquiv : (Fin 2 × Fin 2 × Fin 2) ≃ Tor 1 where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun i := (i 0, i 1, i 2)
  left_inv _ := rfl
  right_inv i := by
    funext a
    fin_cases a <;> rfl

def twoCubeNumerator (i : Tor 1) : ℤ :=
  match (i 0).val + (i 1).val + (i 2).val with
  | 0 => 29
  | 1 => 1
  | 2 => -7
  | _ => -11

theorem twoCube_zero_sum : (∑ i, twoCubeNumerator i) = 0 := by
  rw [← Equiv.sum_comp twoCubeEquiv]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  decide

theorem twoCube_stencil (i : Tor 1) :
    (∑ a, (2 * twoCubeNumerator i - twoCubeNumerator (after a i) -
      twoCubeNumerator (before a i))) = if i = 0 then 168 else -24 := by
  rw [Fin.sum_univ_three]
  obtain ⟨⟨a, b, c⟩, rfl⟩ := twoCubeEquiv.surjective i
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem chargeGreen_twoCube :
    chargeGreen (m := 1) 0 = fun i ↦ (twoCubeNumerator i : ℝ) / 192 := by
  symm
  apply lapGreen_unique
  · rw [← Finset.sum_div, ← Int.cast_sum, twoCube_zero_sum, Int.cast_zero, zero_div]
  · funext i
    have hc : Fintype.card (Tor 1) = 8 := by simp [Tor, Sites, side]
    have he := congrArg (fun z : ℤ ↦ (z : ℝ)) (twoCube_stencil i)
    rw [lap_centered, neutralPoint, siteCharge_eq, hc]
    simp only [← mul_div_assoc, ← sub_div, ← Finset.sum_div]
    by_cases hi : i = 0
    · rw [ite_eq_left hi] at he ⊢
      push_cast at he
      rw [he]
      norm_num
    · rw [ite_eq_right hi] at he ⊢
      push_cast at he
      rw [he]
      norm_num

theorem twoCube_diagonal : chargeGreen (m := 1) 0 0 = 29 / 192 := by
  simp only [chargeGreen_twoCube, show twoCubeNumerator 0 = 29 by decide]
  norm_num

theorem twoCube_adjacent :
    chargeGreen (m := 1) 0 (after 0 0) = 1 / 192 := by
  simp only [chargeGreen_twoCube, show twoCubeNumerator (after 0 0) = 1 by decide, Int.cast_one]

theorem twoCube_opposite : chargeGreen (m := 1) 0 (fun _ ↦ 1) = -(11 / 192) := by
  simp only [chargeGreen_twoCube, show twoCubeNumerator (fun _ ↦ 1) = -11 by decide]
  norm_num

end SeedCore.V5.B8Delta

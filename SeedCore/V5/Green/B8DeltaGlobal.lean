import SeedCore.V5.Green.B8DeltaFlux

/-!
The absolute sum on the whole torus is bounded by three times the
square of its side length. Translation of an arbitrary function by one
edge costs at most the sum of its axial differences.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {m : ℕ}

theorem sum_slices (a : Fin 3) (f : Tor m → ℝ) :
    (∑ i, f i) = ∑ t, ∑ i ∈ slice a t, f i := by
  simp only [slice, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem global_flux_le (p : Tor m) (a : Fin 3) :
    (∑ i, |electro (chargeGreen p) a i|) ≤ (m : ℝ) + 1 := by
  rw [sum_slices a]
  exact (Finset.sum_le_sum (fun t _ ↦ flux_le_one p a t)).trans_eq (by simp)

theorem shift_after (v i : Tor m) (a : Fin 3) :
    v + after a i = after a (v + i) := by
  funext b
  by_cases hab : b = a
  · subst b
    simp [after, add_assoc]
  · simp [after, hab]

theorem flux_shifted_abs (p v : Tor m) (a : Fin 3) (t : Fin (m + 1)) :
    (∑ i ∈ slice a t, |electro (fun j ↦ |chargeGreen p (v + j)|) a i|) ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ slice a t, |electro (chargeGreen p) a (v + i)| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [electro, abs_neg, shift_after]
      exact abs_abs_sub_abs_le_abs_sub _ _
    _ = ∑ i ∈ slice a (v a + t), |electro (chargeGreen p) a i| := by
      simp only [slice, Finset.sum_filter]
      have he := Equiv.sum_comp (Equiv.addLeft v)
        (fun i ↦ if i a = v a + t then |electro (chargeGreen p) a i| else 0)
      simpa only [Equiv.coe_addLeft, Pi.add_apply, add_right_inj] using he
    _ ≤ 1 := flux_le_one p a _

def shiftCost (p v : Tor m) : ℝ :=
  ∑ i, |chargeGreen p i - chargeGreen p (i + v)|

theorem shiftCost_step (p v : Tor m) (a : Fin 3) :
    shiftCost p (after a v) ≤ shiftCost p v + ((m : ℝ) + 1) := by
  have he : (∑ i, |electro (chargeGreen p) a (i + v)|) ≤ (m : ℝ) + 1 :=
    (Equiv.sum_comp (Equiv.addRight v) (fun i ↦ |electro (chargeGreen p) a i|)).trans_le
      (global_flux_le p a)
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [shiftCost, shiftCost, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [shift_after, electro, abs_neg, abs_sub_comm (chargeGreen p (after a (i + v)))]
  exact abs_sub_le _ _ _

open Fin.NatCast in
theorem shiftCost_axis (p v : Tor m) (a : Fin 3) :
    shiftCost p v ≤ shiftCost p (Function.update v a 0) + ((m : ℝ) + 1) ^ 2 := by
  have hu (j : ℕ) :
      shiftCost p (Function.update v a (j : Fin (m + 1))) ≤
        shiftCost p (Function.update v a 0) + (j : ℝ) * ((m : ℝ) + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : after a (Function.update v a (j : Fin (m + 1))) =
          Function.update v a ((j + 1 : ℕ) : Fin (m + 1)) := by
        simp only [after, Function.update_self, Function.update_idem, Nat.cast_succ]
      rw [← he, Nat.cast_succ]
      exact (shiftCost_step p _ a).trans (by linarith)
  have he := hu (v a).val
  rw [Fin.cast_val_eq_self, Function.update_eq_self] at he
  have hj : ((v a).val : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (v a).isLt.le
  exact he.trans (add_le_add le_rfl (by rw [sq]; gcongr))

theorem shiftCost_bound (p v : Tor m) : shiftCost p v ≤ 3 * ((m : ℝ) + 1) ^ 2 := by
  let v₀ := Function.update v 0 0
  let v₁ := Function.update v₀ 1 0
  have he : Function.update v₁ 2 0 = 0 := by
    funext a
    fin_cases a <;> simp [v₀, v₁, Function.update]
  have h₀ := shiftCost_axis p v 0
  have h₁ := shiftCost_axis p v₀ 1
  have h₂ := shiftCost_axis p v₁ 2
  rw [he, show shiftCost p 0 = 0 by simp [shiftCost]] at h₂
  change shiftCost p v ≤ shiftCost p v₀ + _ at h₀
  change shiftCost p v₀ ≤ shiftCost p v₁ + _ at h₁
  linarith

theorem chargeGreen_abs_sum (p : Tor m) :
    (∑ i, |chargeGreen p i|) ≤ 3 * ((m : ℝ) + 1) ^ 2 := by
  have hi (i : Tor m) :
      (Fintype.card (Tor m) : ℝ) * |chargeGreen p i| ≤
        ∑ v, |chargeGreen p i - chargeGreen p (i + v)| := by
    have hz : (∑ v, chargeGreen p (i + v)) = 0 :=
      (Equiv.sum_comp (Equiv.addLeft i) (chargeGreen p)).trans (chargeGreen_zero_mean p)
    have hu := Finset.abs_sum_le_sum_abs (fun v ↦ chargeGreen p i - chargeGreen p (i + v))
      Finset.univ
    rw [Finset.sum_sub_distrib, hz, sub_zero, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hu
    exact hu
  have hn : 0 < (Fintype.card (Tor m) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hi i).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun v _ ↦ shiftCost_bound p v).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

end SeedCore.V5.B8Delta

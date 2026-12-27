import SeedCore.V5.Green.B8DeltaSlices

/-! Uniform absolute flux through every coordinate slice of a periodic cube. -/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {m : ℕ}

def flux (p : Tor m) (a : Fin 3) : Fin (m + 1) → ℝ :=
  sliceNorm a (electro (chargeGreen p) a)

theorem flux_odd (p : Tor m) (a : Fin 3) :
    flux p a (p a - 1) = flux p a (p a) := by
  have he := slice_shift_before (fun i ↦ |electro (chargeGreen p) a i|) a a (p a)
  rw [ite_eq_left rfl] at he
  unfold flux sliceNorm
  rw [← he]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [chargeGreen_field_odd p i a (mem_slice.mp hi), abs_neg]

theorem flux_convex (p : Tor m) (a : Fin 3) (t : Fin (m + 1))
    (ht : t ≠ p a) (ht' : t + 1 ≠ p a) :
    2 * flux p a t ≤ flux p a (t + 1) + flux p a (t - 1) := by
  let u := electro (chargeGreen p) a
  have he : (∑ i ∈ slice a t, polarity (u i) * lap u i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := mem_slice.mp hi
    have hp : i ≠ p := fun h ↦ ht (hi'.symm.trans (congrFun h a))
    have hq : after a i ≠ p := by
      intro h
      apply ht'
      simpa only [after, Function.update_self, hi'] using congrFun h a
    simp only [u, chargeGreen_field_equation, siteCharge_eq, ite_eq_right hp, ite_eq_right hq,
      sub_zero, mul_zero]
  have h := (axisWork_lower a u t a).trans (axisWork_upper a u t)
  rw [ite_eq_left rfl, ite_eq_left rfl, he] at h
  change 2 * sliceNorm a u t ≤ sliceNorm a u (t + 1) + sliceNorm a u (t - 1)
  linarith

theorem flux_at_pole (p : Tor m) (a : Fin 3) :
    3 * flux p a (p a) - flux p a (p a + 1) ≤ 2 := by
  let u := electro (chargeGreen p) a
  refine (axisWork_odd_before a u (p a)
    (fun i hi ↦ chargeGreen_field_odd p i a (mem_slice.mp hi))).trans
      ((axisWork_upper a u (p a)).trans ?_)
  have hp (i : Tor m) : 0 ≤ siteCharge p i := by
    rw [siteCharge_eq]; split <;> norm_num
  have he : (∑ i, siteCharge p (after a i)) = 1 :=
    (Equiv.sum_comp (translation (n := side m) a) (siteCharge p)).trans (sum_siteCharge p)
  calc
    _ ≤ ∑ i ∈ slice a (p a), (siteCharge p i + siteCharge p (after a i)) := by
      refine Finset.sum_le_sum fun i _ ↦ (polarity_le _ _).trans ?_
      rw [show lap u i = _ from chargeGreen_field_equation p i a]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp _), abs_of_nonneg (hp _)])
    _ ≤ ∑ i, (siteCharge p i + siteCharge p (after a i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ ↦ add_nonneg (hp _) (hp _))
    _ = _ := by rw [Finset.sum_add_distrib, sum_siteCharge, he]; norm_num

open Fin.NatCast in
theorem cyclic_max_bound (f : Fin (m + 1) → ℝ) (s : Fin (m + 1))
    (hs : f (s - 1) = f s) (h₀ : 3 * f s - f (s + 1) ≤ 2)
    (hcv : ∀ t, t ≠ s → t + 1 ≠ s → 2 * f t ≤ f (t + 1) + f (t - 1)) (v : Fin (m + 1)) :
    f v ≤ 1 := by
  obtain ⟨t, _, ht⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  have hu (j : Fin (m + 1)) : f j ≤ f t := ht j (Finset.mem_univ _)
  by_contra! h
  have hgt : 1 < f t := h.trans_le (hu v)
  have hne : f s ≠ f t := by linarith [hu (s + 1)]
  have step (i : Fin (m + 1)) (hi : f i = f t) : f (i + 1) = f t := by
    have hi' : i ≠ s := fun he ↦ hne (he ▸ hi)
    by_cases hj : i + 1 = s
    · have he : i = s - 1 := eq_sub_iff_add_eq.mpr hj
      rw [hj, ← hs, ← he, hi]
    · linarith [hcv i hi' hj, hu (i + 1), hu (i - 1)]
  have hall (n : ℕ) : f (t + (n : Fin (m + 1))) = f t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact step _ ih
  have he := hall (s - t).val
  rw [Fin.cast_val_eq_self, show t + (s - t) = s by abel] at he
  exact hne he

/-- The sum of the absolute values of the axial field is
bounded by one. This includes the one-node torus. -/
theorem flux_le_one (p : Tor m) (a : Fin 3) (t : Fin (m + 1)) :
    (∑ i ∈ slice a t, |electro (chargeGreen p) a i|) ≤ 1 :=
  cyclic_max_bound (flux p a) (p a) (flux_odd p a) (flux_at_pole p a)
    (flux_convex p a) t

end SeedCore.V5.B8Delta

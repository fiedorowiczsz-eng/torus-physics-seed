import SeedCore.V5.Green.B8DeltaGlobal
import SeedCore.V5.Green.B8DeltaFlow

/-!
Sharp scaling of the absolute Green mass on arbitrary translated boxes.
An axial flow of size 1/t³ crossing t slices costs at most 1/t².
Summing the cost gives a bound of order 1/t for the box average.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {m t : ℕ}

def boxPair (u : Tor m → ℝ) (t : ℕ) : ℝ :=
  ∑ i, u i * boxMass m t i

theorem boxPair_full (p v : Tor m) :
    boxPair (fun i ↦ |chargeGreen p (v + i)|) (m + 1) ≤ 3 / ((m : ℝ) + 1) := by
  have he (j : Fin (m + 1)) : axisMass (m + 1) j = 1 / ((m + 1 : ℕ) : ℝ) :=
    ite_eq_left j.isLt
  have hs : (∑ i : Tor m, |chargeGreen p (v + i)|) ≤ 3 * ((m : ℝ) + 1) ^ 2 :=
    (Equiv.sum_comp (Equiv.addLeft v) (fun i ↦ |chargeGreen p i|)).trans_le
      (chargeGreen_abs_sum p)
  simp only [boxPair, boxMass, he, ← Finset.sum_mul, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by field_simp)

variable {u : Tor m → ℝ}

theorem boxFlow_cost (ht : 0 < t) (hm : t ≤ m) (a : Fin 3)
    (hu : ∀ s, (∑ i ∈ slice a s, |electro u a i|) ≤ 1) :
    (∑ i, electro u a i * boxFlow m t a i) ≤ (1 / (t : ℝ)) ^ 2 := by
  have he (s : Fin (m + 1)) :
      (∑ i ∈ slice a s, electro u a i * boxFlow m t a i) ≤
        axisMass t s * (1 / (t : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ slice a s, |electro u a i| * (axisMass t s * (1 / (t : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, ← mem_slice.mp hi]
        exact mul_le_mul_of_nonneg_left (boxFlow_axis_bound m ht a i) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg (axisMass_nonneg _ _) (by positivity)) (hu s)
  rw [sum_slices a]
  exact (Finset.sum_le_sum fun s _ ↦ he s).trans_eq
    (by rw [← Finset.sum_mul, axisMass_sum ht (by omega), one_mul])

theorem boxPair_step (ht : 0 < t) (hm : t ≤ m)
    (hu : ∀ a s, (∑ i ∈ slice a s, |electro u a i|) ≤ 1) :
    boxPair u t - boxPair u (t + 1) ≤ 6 * (1 / (t : ℝ) - 1 / ((t : ℝ) + 1)) := by
  have he : boxPair u t - boxPair u (t + 1) = dotLinks (electro u) (boxFlow m t) := by
    rw [integration_by_parts, boxFlow_divergence ht hm]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, boxPair]
  rw [he, dotLinks]
  calc
    _ ≤ ∑ _a : Fin 3, (1 / (t : ℝ)) ^ 2 :=
      Finset.sum_le_sum fun a _ ↦ boxFlow_cost ht hm a (hu a)
    _ = 3 * (1 / (t : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have h : 1 ≤ (t : ℝ) := by exact_mod_cast ht
      field_simp
      linarith

theorem boxPair_compare (ht : 0 < t) {s : ℕ} (hts : t ≤ s) (hm : s ≤ m + 1)
    (hu : ∀ a r, (∑ i ∈ slice a r, |electro u a i|) ≤ 1) :
    boxPair u t - boxPair u s ≤ 6 * (1 / (t : ℝ) - 1 / (s : ℝ)) := by
  induction s, hts using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have h₁ := ih (by omega)
    have h₂ := boxPair_step (ht.trans_le hs) (show s ≤ m by omega) hu
    rw [Nat.cast_succ]
    linarith

theorem boxPair_abs_bound (p v : Tor m) (ht : 0 < t) (hm : t ≤ m + 1) :
    boxPair (fun i ↦ |chargeGreen p (v + i)|) t ≤ 6 / (t : ℝ) := by
  have h₁ := boxPair_compare ht hm le_rfl (u := fun i ↦ |chargeGreen p (v + i)|)
    (flux_shifted_abs p v)
  rw [Nat.cast_succ] at h₁
  have h₂ := boxPair_full p v
  have h₃ : 0 < 1 / ((m : ℝ) + 1) := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith

/-- Upper bound on the absolute mass inside a box in lattice units.
The lower corner v and the pole p may be chosen independently. -/
theorem chargeGreen_box_bound (p v : Tor m) (ht : 0 < t) (hm : t ≤ m + 1)
    (s : Finset (Tor m)) (hs : ∀ i ∈ s, ∀ a, (i a).val < t) :
    (∑ i ∈ s, |chargeGreen p (v + i)|) ≤ 6 * (t : ℝ) ^ 2 := by
  have he (i : Tor m) (hi : i ∈ s) :
      boxMass m t i = (1 / (t : ℝ)) ^ 3 := by
    simp only [boxMass, axisMass, ite_eq_left (hs i hi _)]
    ring
  have hu : (∑ i ∈ s, |chargeGreen p (v + i)|) * (1 / (t : ℝ)) ^ 3 ≤
      boxPair (fun i ↦ |chargeGreen p (v + i)|) t := by
    rw [Finset.sum_mul, boxPair]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) ?_)
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [he i hi]
    · intro i _ _
      exact mul_nonneg (abs_nonneg _) (mul_nonneg
        (mul_nonneg (axisMass_nonneg _ _) (axisMass_nonneg _ _)) (axisMass_nonneg _ _))
  have hb := hu.trans (boxPair_abs_bound p v ht hm)
  field_simp at hb
  rwa [mul_comm (6 : ℝ)]

theorem chargeGreen_bound (p i : Tor m) : |chargeGreen p i| ≤ 6 := by
  have he := chargeGreen_box_bound p i (show 0 < 1 by decide) (Nat.succ_pos m)
    {0} (by simp)
  simpa using he

end SeedCore.V5.B8Delta

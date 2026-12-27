import SeedCore.V5.Green.B8DeltaSymmetry

/-!
A slicing inequality for the discrete Laplacian. Testing by the sign on a
coordinate slice makes all terms in the two transverse directions nonnegative.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge

namespace SeedCore.V5.B8Delta

variable {m : ℕ}

def slice (a : Fin 3) (t : Fin (m + 1)) : Finset (Tor m) :=
  Finset.univ.filter fun i ↦ i a = t

@[simp] theorem mem_slice {a : Fin 3} {t : Fin (m + 1)} {i : Tor m} :
    i ∈ slice a t ↔ i a = t := by simp [slice]

theorem slice_shift_after (u : Tor m → ℝ) (a b : Fin 3) (t : Fin (m + 1)) :
    (∑ i ∈ slice a t, u (after b i)) =
      ∑ i ∈ slice a (if a = b then t + 1 else t), u i := by
  let s := if a = b then t + 1 else t
  have he (i : Tor m) : (after b i) a = s ↔ i a = t := by
    by_cases hab : a = b
    · subst b
      simp [s, after]
    · simp [s, after, hab]
  unfold slice
  rw [Finset.sum_filter, Finset.sum_filter]
  exact (Finset.sum_congr rfl fun i _ ↦
    if_congr (he i).symm rfl rfl).trans
      (Equiv.sum_comp (translation (n := side m) b) (fun i ↦ if i a = s then u i else 0))

theorem slice_shift_before (u : Tor m → ℝ) (a b : Fin 3) (t : Fin (m + 1)) :
    (∑ i ∈ slice a t, u (before b i)) =
      ∑ i ∈ slice a (if a = b then t - 1 else t), u i := by
  let s := if a = b then t - 1 else t
  have he (i : Tor m) : (before b i) a = s ↔ i a = t := by
    by_cases hab : a = b
    · subst b
      simp [s, before]
    · simp [s, before, hab]
  unfold slice
  rw [Finset.sum_filter, Finset.sum_filter]
  exact (Finset.sum_congr rfl fun i _ ↦
    if_congr (he i).symm rfl rfl).trans
      (Equiv.sum_comp (translation (n := side m) b).symm (fun i ↦ if i a = s then u i else 0))

def sliceNorm (a : Fin 3) (u : Tor m → ℝ) (t : Fin (m + 1)) : ℝ :=
  ∑ i ∈ slice a t, |u i|

def polarity (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem polarity_self (x : ℝ) : polarity x * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [polarity, hx, abs_of_nonneg hx]
  · simp [polarity, hx, abs_of_neg (not_le.mp hx)]

theorem polarity_le (x y : ℝ) : polarity x * y ≤ |y| := by
  unfold polarity
  split
  · simpa only [one_mul] using le_abs_self y
  · simpa only [neg_one_mul] using neg_le_abs y

def axisWork (a : Fin 3) (u : Tor m → ℝ) (t : Fin (m + 1)) (b : Fin 3) : ℝ :=
  ∑ i ∈ slice a t, polarity (u i) * (2 * u i - u (after b i) - u (before b i))

theorem axisWork_eq (a : Fin 3) (u : Tor m → ℝ) (t : Fin (m + 1)) (b : Fin 3) :
    axisWork a u t b = 2 * sliceNorm a u t -
      (∑ i ∈ slice a t, polarity (u i) * u (after b i)) -
      (∑ i ∈ slice a t, polarity (u i) * u (before b i)) := by
  unfold axisWork sliceNorm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← polarity_self (u i)]; ring

theorem axisWork_lower (a : Fin 3) (u : Tor m → ℝ) (t : Fin (m + 1)) (b : Fin 3) :
    2 * sliceNorm a u t - sliceNorm a u (if a = b then t + 1 else t) -
      sliceNorm a u (if a = b then t - 1 else t) ≤ axisWork a u t b := by
  rw [axisWork_eq]
  have h₁ : (∑ i ∈ slice a t, polarity (u i) * u (after b i)) ≤
      sliceNorm a u (if a = b then t + 1 else t) := by
    exact (Finset.sum_le_sum fun i _ ↦ polarity_le (u i) (u (after b i))).trans_eq
      (slice_shift_after (fun i ↦ |u i|) a b t)
  have h₂ : (∑ i ∈ slice a t, polarity (u i) * u (before b i)) ≤
      sliceNorm a u (if a = b then t - 1 else t) := by
    exact (Finset.sum_le_sum fun i _ ↦ polarity_le (u i) (u (before b i))).trans_eq
      (slice_shift_before (fun i ↦ |u i|) a b t)
  linarith

theorem axisWork_upper (a : Fin 3) (u : ScalarField (side m)) (t : Fin (m + 1)) :
    axisWork a u t a ≤ ∑ i ∈ slice a t, polarity (u i) * lap u i := by
  have he : (∑ b, axisWork a u t b) =
      ∑ i ∈ slice a t, polarity (u i) * lap u i := by
    unfold axisWork
    rw [Finset.sum_comm]
    simp only [lap_centered, Finset.mul_sum]
  rw [← he, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun b hb ↦ ?_)
  have h := axisWork_lower a u t b
  rw [ite_eq_right (Finset.mem_erase.mp hb).1.symm, ite_eq_right (Finset.mem_erase.mp hb).1.symm] at h
  linarith

theorem axisWork_odd_before (a : Fin 3) (u : Tor m → ℝ) (t : Fin (m + 1))
    (he : ∀ i ∈ slice a t, u (before a i) = -u i) :
    3 * sliceNorm a u t - sliceNorm a u (t + 1) ≤ axisWork a u t a := by
  have hu : (∑ i ∈ slice a t, polarity (u i) * u (before a i)) = -sliceNorm a u t := by
    rw [sliceNorm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [he i hi, mul_neg, polarity_self]
  have hv : (∑ i ∈ slice a t, polarity (u i) * u (after a i)) ≤ sliceNorm a u (t + 1) := by
    refine (Finset.sum_le_sum fun i _ ↦ polarity_le (u i) (u (after a i))).trans_eq ?_
    simpa [sliceNorm] using slice_shift_after (fun i ↦ |u i|) a a t
  rw [axisWork_eq, hu]
  linarith

end SeedCore.V5.B8Delta

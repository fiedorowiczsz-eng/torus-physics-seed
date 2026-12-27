import SeedCore.V5.Green.B8GreenRates
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # B8.1. Jawny ogon kwadratów współczynników okresowej funkcji Greena

Zliczamy punkty kolejnych sześciennych warstw w ℤ³. Nierówność
teleskopowa daje kontrolę ogona przez odwrotność promienia.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)

def spectralBox (r : ℕ) : Finset Wave :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(r : ℤ)) (r : ℤ)

theorem mem_box (k : Wave) (r : ℕ) :
    k ∈ spectralBox r ↔ ∀ a, (k a).natAbs ≤ r := by
  simp only [spectralBox, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun a => by omega

theorem mem_box_neg (k : Wave) (r : ℕ) :
    -k ∈ spectralBox r ↔ k ∈ spectralBox r := by
  simp [mem_box]

theorem card_box (r : ℕ) : (spectralBox r).card = (2 * r + 1) ^ 3 := by
  rw [spectralBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem box_mono {r s : ℕ} (h : r ≤ s) : spectralBox r ⊆ spectralBox s := by
  intro k hk
  exact (mem_box _ _).mpr fun a => ((mem_box _ _).mp hk a).trans h

theorem box_covers (t : Finset Wave) (r : ℕ) :
    ∃ R : ℕ, r ≤ R ∧ t ⊆ spectralBox R := by
  let R := t.sup fun k => Finset.univ.sup fun a => (k a).natAbs
  refine ⟨max r R, le_max_left _ _, ?_⟩
  intro k hk
  refine (mem_box _ _).mpr fun a => le_trans ?_ (le_max_right r R)
  exact (Finset.le_sup (f := fun b => (k b).natAbs) (Finset.mem_univ _)).trans
    (Finset.le_sup (f := fun l => Finset.univ.sup fun b => (l b).natAbs) hk)

def freeCoeff (k : Wave) : ℝ := (eigen k)⁻¹

theorem freeCoeff_zero : freeCoeff 0 = 0 := by rw [freeCoeff, eigen_zero, inv_zero]

theorem freeCoeff_even (k : Wave) : freeCoeff (-k) = freeCoeff k := by
  simp [freeCoeff, eigen, radiusSq, momentum]

theorem freeCoeff_nonneg (k : Wave) : 0 ≤ freeCoeff k := by
  unfold freeCoeff eigen radiusSq
  exact inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem outside_eigen {r : ℕ} {k : Wave} (hk : k ∉ spectralBox r) :
    16 * ((r : ℝ) + 1) ^ 2 ≤ eigen k := by
  rw [mem_box, not_forall] at hk
  obtain ⟨a, ha⟩ := hk
  have hc : ((r : ℝ) + 1) ≤ |(k a : ℝ)| := by
    have hu : ((r + 1 : ℕ) : ℝ) ≤ ((k a).natAbs : ℝ) :=
      Nat.cast_le.mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] using hu
  have hp := Real.sin_lt Real.pi_div_two_pos
  rw [Real.sin_pi_div_two] at hp
  have hm : 4 * (r + 1 : ℝ) ≤ |momentum k a| := by
    rw [momentum, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul (by linarith) hc (by positivity) (by positivity)
  calc
    _ = (4 * (r + 1 : ℝ)) ^ 2 := by ring
    _ ≤ |momentum k a| ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
    _ = momentum k a ^ 2 := sq_abs _
    _ ≤ eigen k := Finset.single_le_sum (f := fun b => momentum k b ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem shell_card (r : ℕ) :
    (((spectralBox (r + 1) \ spectralBox r).card : ℕ) : ℝ) ≤ 32 * (r + 1 : ℝ) ^ 2 := by
  have h := box_mono (Nat.le_succ r)
  rw [Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h), card_box, card_box]
  push_cast
  linarith [sq_nonneg (r : ℝ), Nat.cast_nonneg (α := ℝ) r]

theorem shell_bound (r : ℕ) :
    (∑ k ∈ spectralBox (r + 1) \ spectralBox r, freeCoeff k ^ 2) ≤
      1 / (4 * (r + 1 : ℝ)) - 1 / (4 * (r + 2 : ℝ)) := by
  calc
    _ ≤ ∑ _ ∈ spectralBox (r + 1) \ spectralBox r, ((16 * (r + 1 : ℝ) ^ 2)⁻¹) ^ 2 := by
      refine Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (freeCoeff_nonneg k) ?_ 2
      have he := outside_eigen (Finset.mem_sdiff.mp hk).2
      exact (inv_le_inv₀ (lt_of_lt_of_le (by positivity) he) (by positivity)).mpr he
    _ ≤ 32 * (r + 1 : ℝ) ^ 2 * ((16 * (r + 1 : ℝ) ^ 2)⁻¹) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (shell_card r) (sq_nonneg _)
    _ = 1 / (8 * (r + 1 : ℝ) ^ 2) := by field_simp; norm_num
    _ ≤ _ := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) r]

def tailSq (r : ℕ) (k : Wave) : ℝ := if k ∈ spectralBox r then 0 else freeCoeff k ^ 2

theorem tailSq_bounds (r : ℕ) (k : Wave) : 0 ≤ tailSq r k ∧ tailSq r k ≤ freeCoeff k ^ 2 := by
  unfold tailSq
  split <;> simp [sq_nonneg]

private theorem telescoping_tail {r R : ℕ} (hr : r ≤ R) :
    (∑ k ∈ spectralBox R, tailSq r k) ≤ 1 / (4 * (r + 1 : ℝ)) - 1 / (4 * (R + 1 : ℝ)) := by
  induction R, hr using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact (Finset.sum_eq_zero fun k hk => by rw [tailSq, ite_eq_left hk]).le
  | succ R _ ih =>
    rw [← Finset.sum_sdiff (box_mono (Nat.le_succ R)), Nat.cast_add, Nat.cast_one]
    have hs := (Finset.sum_le_sum (s := spectralBox (R + 1) \ spectralBox R)
      fun k _ => (tailSq_bounds r k).2).trans (shell_bound R)
    rw [show (R : ℝ) + 1 + 1 = R + 2 by ring]
    linarith

/-- Niezależne od kształtu skończonego zbioru częstotliwości. -/
theorem finite_tail (r : ℕ) (t : Finset Wave) :
    (∑ k ∈ t, tailSq r k) ≤ 1 / (4 * (r + 1 : ℝ)) := by
  obtain ⟨R, hr, ht⟩ := box_covers t r
  exact (Finset.sum_le_sum_of_subset_of_nonneg ht (fun k _ _ => (tailSq_bounds r k).1)).trans
    ((telescoping_tail hr).trans (sub_le_self _ (by positivity)))

theorem freeCoeff_summable : Summable (fun k => freeCoeff k ^ 2) := by
  have he (k : Wave) : freeCoeff k ^ 2 = tailSq 0 k := by
    by_cases h : k ∈ spectralBox 0
    · have h₀ : k = 0 := by
        funext a
        have ha := (mem_box _ _).mp h a
        change k a = 0
        omega
      rw [tailSq, ite_eq_left h, h₀, freeCoeff_zero, zero_pow (by decide)]
    · rw [tailSq, ite_eq_right h]
  simp_rw [he]
  exact summable_of_sum_le (fun k => (tailSq_bounds 0 k).1) (finite_tail 0)

end SeedCore.V5.B8Green

end

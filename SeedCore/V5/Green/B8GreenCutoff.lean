import SeedCore.V5.Green.B8GreenTail
import SeedCore.V5.Green.B8GreenL2

/-! # B8.1. Widmo interpolacji rzeczywistego jądra na torusie

Reprezentanci minimalni są jednoznaczni także przy parzystym okresie.
Po wzięciu części rzeczywistej częstotliwości ±k występują symetrycznie.
Przybliżenie jądra traci mody poza pasmem, co daje inny rząd błędu
w normie kwadratowej niż działanie na ustalonej funkcji testowej.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)

def listed (N : ℕ) (k : Wave) : Prop := balanced N (residue N k) = k

instance listedDecidable (N : ℕ) (k : Wave) : Decidable (listed N k) :=
  inferInstanceAs (Decidable (balanced N (residue N k) = k))

theorem listed_of_inner {N : ℕ} {k : Wave} (hk : k ∈ spectralBox (N / 2)) : listed N k := by
  funext a
  have ha := (mem_box _ _).mp hk a
  change (k a : ZMod (N + 1)).valMinAbs = k a
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by omega, by omega⟩

theorem listed_resolved {N : ℕ} {k : Wave} (hk : listed N k) : Resolved N k := by
  have h := balanced_resolved N (residue N k)
  rw [show balanced N (residue N k) = k from hk] at h
  exact h

theorem listed_in_box {N : ℕ} {k : Wave} (hk : listed N k) :
    k ∈ spectralBox ((N + 1) / 2) := by
  exact (mem_box _ _).mpr fun a => by have h := listed_resolved hk a; omega

def latticeCoeff (N : ℕ) (k : Wave) : ℝ :=
  if listed N k then (gridEigen N k)⁻¹ else 0

def densityCoeff (N : ℕ) (k : Wave) : ℝ :=
  (latticeCoeff N k + latticeCoeff N (-k)) / 2

def windowSq (N : ℕ) (k : Wave) : ℝ :=
  if k ∈ spectralBox ((N + 1) / 2) then (spacing N ^ 2 / 4) ^ 2 else 0

theorem windowSq_nonneg (N : ℕ) (k : Wave) : 0 ≤ windowSq N k := by
  unfold windowSq
  split <;> positivity

theorem latticeCoeff_error (N : ℕ) (k : Wave) :
    (latticeCoeff N k - freeCoeff k) ^ 2 ≤ windowSq N k + tailSq (N / 2) k := by
  by_cases hk : listed N k
  · have hc : nyquistConstant ≤ 1 / 4 := sub_le_self _ (by positivity)
    rw [latticeCoeff, ite_eq_left hk, windowSq, ite_eq_left (listed_in_box hk), freeCoeff]
    refine le_trans ?_ (le_add_of_nonneg_right (tailSq_bounds _ _).1)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (inverse_symbol_optimal (listed_resolved hk)).trans
      ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by ring))
  · have hm : k ∉ spectralBox (N / 2) := mt listed_of_inner hk
    rw [latticeCoeff, ite_eq_right hk, zero_sub, neg_sq, tailSq, ite_eq_right hm]
    exact le_add_of_nonneg_left (windowSq_nonneg _ _)

theorem densityCoeff_error (N : ℕ) (k : Wave) :
    (densityCoeff N k - freeCoeff k) ^ 2 ≤ windowSq N k + tailSq (N / 2) k := by
  have h₁ := latticeCoeff_error N k
  have h₂ := latticeCoeff_error N (-k)
  have hw : windowSq N (-k) = windowSq N k := by simp only [windowSq, mem_box_neg]
  have ht : tailSq (N / 2) (-k) = tailSq (N / 2) k := by
    simp only [tailSq, mem_box_neg, freeCoeff_even]
  rw [hw, ht, freeCoeff_even] at h₂
  rw [densityCoeff]
  linarith [sq_nonneg (latticeCoeff N k - latticeCoeff N (-k))]

theorem finite_window (N : ℕ) (t : Finset Wave) :
    (∑ k ∈ t, windowSq N k) ≤ spacing N / 2 := by
  let R := (N + 1) / 2
  have hc : (t.filter (fun k => k ∈ spectralBox R)).card ≤ (2 * (N + 1)) ^ 3 := by
    have hu : t.filter (fun k => k ∈ spectralBox R) ⊆ spectralBox R :=
      fun _ hk => (Finset.mem_filter.mp hk).2
    refine (Finset.card_le_card hu).trans ?_
    rw [card_box]
    exact Nat.pow_le_pow_left (by unfold R; omega) _
  unfold windowSq
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hc)
    (sq_nonneg _)).trans_eq ?_
  unfold spacing
  push_cast
  field_simp
  norm_num

/-- Oszacowanie błędu na dowolnym skończonym zbiorze częstotliwości. -/
theorem finite_density_error (N : ℕ) (t : Finset Wave) :
    (∑ k ∈ t, (densityCoeff N k - freeCoeff k) ^ 2) ≤ spacing N := by
  refine (Finset.sum_le_sum (fun k _ => densityCoeff_error N k)).trans ?_
  rw [Finset.sum_add_distrib]
  have ht : 1 / (4 * (((N / 2 : ℕ) : ℝ) + 1)) ≤ spacing N / 2 := by
    rw [spacing, ← div_mul_eq_div_div]
    have hn : (N : ℝ) + 1 ≤ 2 * (((N / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show N + 1 ≤ 2 * (N / 2 + 1) by omega)
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact (add_le_add (finite_window N t) ((finite_tail (N / 2) t).trans ht)).trans_eq
    (by ring)

/-- Sześcian częstotliwości całkowicie pominiętych przez interpolację. -/
def farBox (N : ℕ) : Finset Wave :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc ((N : ℤ) + 1) (2 * (N : ℤ) + 1)

theorem farBox_card (N : ℕ) : (farBox N).card = (N + 1) ^ 3 := by
  rw [farBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

theorem farBox_miss {N : ℕ} {k : Wave} (hk : k ∈ farBox N) :
    densityCoeff N k = 0 ∧ 0 < eigen k := by
  have ha : (N : ℤ) + 1 ≤ k 0 :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk 0)).1
  have h₀ : k ≠ 0 := by
    intro he
    rw [he, Pi.zero_apply] at ha
    omega
  have hm : k ∉ spectralBox ((N + 1) / 2) := by
    intro h
    have hb := (mem_box _ _).mp h 0
    omega
  have h₁ : ¬ listed N k := mt listed_in_box hm
  have h₂ : ¬ listed N (-k) := mt listed_in_box (mt (mem_box_neg _ _).mp hm)
  exact ⟨by simp [densityCoeff, latticeCoeff, h₁, h₂], eigen_pos h₀⟩

theorem farBox_eigen {N : ℕ} {k : Wave} (hk : k ∈ farBox N) :
    eigen k ≤ 48 * Real.pi ^ 2 * (N + 1 : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin 3, (2 * Real.pi * (2 * (N + 1 : ℝ))) ^ 2 := by
      unfold eigen radiusSq
      refine Finset.sum_le_sum fun a _ => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk a)
      have hn : 0 ≤ (k a : ℝ) := by exact_mod_cast (show 0 ≤ k a by omega)
      have hb : (k a : ℝ) ≤ 2 * (N + 1 : ℝ) := by
        exact_mod_cast (show k a ≤ 2 * ((N : ℤ) + 1) by omega)
      rw [momentum]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hb (by positivity)) _
    _ = _ := by rw [Fin.sum_univ_three]; ring

/-- Dopasowana dolna granica z bloku (N+1)³ brakujących modów. -/
theorem farBox_error (N : ℕ) :
    spacing N / (48 * Real.pi ^ 2) ^ 2 ≤
      ∑ k ∈ farBox N, (densityCoeff N k - freeCoeff k) ^ 2 := by
  calc
    _ = ∑ _ ∈ farBox N, ((48 * Real.pi ^ 2 * (N + 1 : ℝ) ^ 2)⁻¹) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, farBox_card, spacing]
      push_cast
      field_simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨he, hp⟩ := farBox_miss hk
      rw [he, zero_sub, neg_sq, freeCoeff]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) hp).mpr (farBox_eigen hk)) _

end SeedCore.V5.B8Green

end

import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Warunek pozostawania w otwartej gałęzi

Oszacowanie ma postać nierówności sprawdzalnej w chwili początkowej.
Wykorzystuje oryginalną normę, energię i granicę energii JR z L5.
Dla każdego ustalonego stanu istnieją spełniające ją dodatnie sprzężenia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {m r gY q : ℝ} {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}

theorem flux_square_bound (A E : LinkArray n) (a b : Fin 3) (x : Sites n) :
    flux A a b x ^ 2 ≤ 2 * emEnergy A E := by
  let B := fun y => flux A 0 1 y ^ 2 + flux A 0 2 y ^ 2 + flux A 1 2 y ^ 2
  have hb (y) : 0 ≤ B y := by unfold B; positivity
  have hp (i j) : flux A i j x ^ 2 = flux A j i x ^ 2 := by
    rw [flux_skew A i j, neg_sq]
  have hz (i) : flux A i i x = 0 := by linarith [flux_skew A i i x]
  have he : 0 ≤ ∑ i, ∑ y, E i y ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    flux A a b x ^ 2 ≤ B x := by
      have hdiag (i) : flux A i i x ^ 2 ≤ B x := by rw [hz, zero_pow (by decide)]; exact hb x
      have h01 : flux A 0 1 x ^ 2 ≤ B x := by
        unfold B
        linarith [sq_nonneg (flux A 0 2 x), sq_nonneg (flux A 1 2 x)]
      have h02 : flux A 0 2 x ^ 2 ≤ B x := by
        unfold B
        linarith [sq_nonneg (flux A 0 1 x), sq_nonneg (flux A 1 2 x)]
      have h12 : flux A 1 2 x ^ 2 ≤ B x := by
        unfold B
        linarith [sq_nonneg (flux A 0 1 x), sq_nonneg (flux A 0 2 x)]
      fin_cases a <;> fin_cases b
      · exact hdiag 0
      · exact h01
      · exact h02
      · exact (hp 1 0).le.trans h01
      · exact hdiag 1
      · exact h12
      · exact (hp 2 0).le.trans h02
      · exact (hp 2 1).le.trans h12
      · exact hdiag 2
    _ ≤ ∑ y, B y := Finset.single_le_sum (fun y _ => hb y) (Finset.mem_univ _)
    _ ≤ 2 * emEnergy A E := by unfold B emEnergy; linarith

def energyCeiling (u : SeedPair) (m r gY q : ℝ) (s : JRState n) : ℝ :=
  jrCoupledEnergy u m r gY q s + (|m| + 3 + 6 * |r| + |gY|) * jrTotalNorm s

def initialSmall (u : SeedPair) (m r gY q : ℝ) (s : JRState n) : Prop :=
  2 * q ^ 2 * energyCeiling u m r gY q s < Real.pi ^ 2

/-- Nie trzeba zakładać ograniczenia strumieni w przyszłości ani przeszłości. -/
theorem all_angles_small (hu : normSq u = 1)
    (hd : embeddedJRMaxwell u m r gY q Ψ A E)
    (hc : initialSmall u m r gY q (Ψ 0,A 0,E 0)) (t : ℝ) (a b : Fin 3) (x : Sites n) :
    |q * flux (A t) a b x| < Real.pi := by
  apply (sq_lt_sq₀ (abs_nonneg _) Real.pi_pos.le).mp
  rw [sq_abs, mul_pow]
  have he : emEnergy (A t) (E t) ≤ energyCeiling u m r gY q (Ψ 0,A 0,E 0) :=
    jrEM_uniform_bound hu hd t
  exact lt_of_le_of_lt (by
    rw [mul_comm (2 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((flux_square_bound (A t) (E t) a b x).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))) (sq_nonneg q))
    (show 2 * q ^ 2 * energyCeiling u m r gY q (Ψ 0,A 0,E 0) < _ from hc)

omit [∀ a, NeZero (n a)] in
theorem small_charge_for_bound (R : ℝ) : ∃ q : ℝ, 0 < q ∧ 2 * q ^ 2 * R < Real.pi ^ 2 := by
  let d := 1 + Real.sqrt |2 * R|
  have hd : 0 < d := by unfold d; positivity
  have h : 2 * R < d ^ 2 := by
    unfold d
    nlinarith [le_abs_self (2 * R), Real.sq_sqrt (abs_nonneg (2 * R)),
      Real.sqrt_nonneg |2 * R|]
  refine ⟨Real.pi / d, div_pos Real.pi_pos hd, ?_⟩
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hd)]
  linarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos Real.pi_pos)]

theorem small_charge_exists (hu : normSq u = 1) (m r gY : ℝ) (s : JRState n) :
    ∃ q : ℝ, 0 < q ∧ initialSmall u m r gY q s := by
  let R := emEnergy s.2.1 s.2.2 + 2 * ((|m| + 3 + 6 * |r| + |gY|) * jrTotalNorm s)
  obtain ⟨q,hq,hc⟩ := small_charge_for_bound R
  have he : energyCeiling u m r gY q s ≤ R := by
    have hh := (abs_le.mp (jrEnergy_abs_le hu m r gY q s.2.1 s.1)).2
    unfold energyCeiling jrCoupledEnergy R jrTotalNorm
    linarith
  exact ⟨q,hq,lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity)) hc⟩

end SeedCore.V5.B1Restrict

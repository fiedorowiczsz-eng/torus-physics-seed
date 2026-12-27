import SeedCore.V5.Charge.ChargeCStateExact

/-!
# Wspólny okres faz całkowitych wielokrotności q

Dla skończonego zbioru współczynników wystarczy największy wspólny
dzielnik ich modułów. Dopuszczamy puste zbiory i współczynniki zerowe.
Równość jąder faz q i gq dla g naturalnego oraz q ≠ 0 wymusza g = 1.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {q t : ℝ} {ι : Type}

theorem phase_charge_add (a b t : ℝ) :
    phase (a + b) t = phase a t * phase b t := by
  rw [phase,phase,phase,add_mul,SeedAlternatives.phase_add]

theorem phase_multiple {a : ℝ} (h : phase a t = 1) (k : ℤ) :
    phase ((k : ℝ) * a) t = 1 := by
  induction k using Int.induction_on with
  | zero => rw [Int.cast_zero,zero_mul,phase_zero]
  | succ k ih => rw [Int.cast_add,Int.cast_one,add_mul,one_mul,phase_charge_add,ih,h,one_mul]
  | pred k ih =>
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,sub_eq_add_neg,phase_charge_add,
      ih,phase_negate,h,star_one,one_mul]

theorem phase_of_dvd {a b : ℤ} (hab : a ∣ b) (h : phase ((a : ℝ) * q) t = 1) :
    phase ((b : ℝ) * q) t = 1 := by
  obtain ⟨k,rfl⟩ := hab
  rw [Int.cast_mul,mul_comm (a : ℝ),mul_assoc]
  exact phase_multiple h k

theorem phase_natAbs (a : ℤ) (q t : ℝ) :
    phase ((a : ℝ) * q) t = 1 ↔ phase ((a.natAbs : ℝ) * q) t = 1 := by
  have hh : ((a : ℝ) = (a.natAbs : ℝ)) ∨ ((a : ℝ) = -(a.natAbs : ℝ)) := by
    rcases Int.natAbs_eq a with ha | ha
    · exact Or.inl (by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) ha)
    · right
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) ha
  rcases hh with h | h
  · rw [h]
  · rw [h,neg_mul,phase_negate]
    exact ⟨fun hz => by simpa only [star_star,star_one] using congrArg star hz,
      fun hz => by rw [hz,star_one]⟩

theorem phase_gcd {a b : ℕ} (ha : phase ((a : ℝ) * q) t = 1)
    (hb : phase ((b : ℝ) * q) t = 1) :
    phase (((a.gcd b : ℕ) : ℝ) * q) t = 1 := by
  have he := congrArg (fun z : ℤ => (z : ℝ)) (Nat.gcd_eq_gcd_ab a b)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul] at he
  rw [he,add_mul,phase_charge_add,mul_comm (a : ℝ),mul_assoc,mul_comm (b : ℝ),
    mul_assoc (a.gcdB b : ℝ)]
  rw [phase_multiple ha,phase_multiple hb,one_mul]

theorem phase_finset_gcd (S : Finset ι) (k : ι → ℤ) (q t : ℝ) :
    (∀ i ∈ S, phase ((k i : ℝ) * q) t = 1) ↔
      phase (((S.gcd fun i => (k i).natAbs : ℕ) : ℝ) * q) t = 1 := by
  classical
  constructor
  · induction S using Finset.induction_on with
    | empty => intro _; rw [Finset.gcd_empty,Nat.cast_zero,zero_mul,phase_zero]
    | @insert a S _ ih =>
      intro h
      rw [Finset.gcd_insert]
      exact phase_gcd ((phase_natAbs _ q t).mp (h a (Finset.mem_insert_self _ _)))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  · intro h i hi
    apply phase_of_dvd (Int.ofNat_dvd_left.mpr
      (Finset.gcd_dvd (f := fun i => (k i).natAbs) hi))
    rwa [Int.cast_natCast]

theorem phase_gcd_one (hq : q ≠ 0) {g : ℕ}
    (h : ∀ t, phase ((g : ℝ) * q) t = 1 → phase q t = 1) : g = 1 := by
  have hn : g ≠ 0 := by
    intro hg
    have hu := h (Real.pi / q)
    simp [hg,phase_zero] at hu
    simp [phase,mul_div_cancel₀ _ hq,fourierPhase_eq,rot] at hu
    norm_num at hu
  have hn' := mul_ne_zero (Nat.cast_ne_zero.mpr hn : (g : ℝ) ≠ 0) hq
  obtain ⟨k,hk⟩ := period_multiple hn' (h _ (phase_period hn'))
  have he : (1 : ℝ) = (g : ℝ) * (k : ℝ) := by
    apply mul_right_cancel₀ hq
    rw [one_mul,mul_comm (g : ℝ),mul_assoc]
    exact hk
  have hi : (1 : ℤ) = (g : ℤ) * k := by exact_mod_cast he
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp (show (g : ℤ) ∣ 1 from ⟨k,hi⟩))

end SeedCore.V5.ChargeC

import SeedCore.V5.Charge.ChargeCMarker
import SeedCore.V5.Charge.ChargeCSupport

/-!
# Przeskalowanie amplitudy dla jednej grupy smaków

Każdy smak grupy dostaje taką samą gęstość, lecz własną fazę.
Skala jest dodatnia, bo suma ładunków ma znak żądanej wagi a.
Suma ważonych gęstości elektrycznych ma wynosić a razy gęstość
spinora wejściowego. Dla każdej kopii ładunek koloru jest zerowy.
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
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} {d : Model ι} {S : Finset ι} {a : ℝ}

def groupScale (d : Model ι) (S : Finset ι) (a : ℝ) : ℝ :=
  Real.sqrt (a / ((∑ i ∈ S, d.Q i) * (d.weight * 2)))

theorem groupScale_pos (h : 0 < (∑ i ∈ S, d.Q i) * a) : 0 < groupScale d S a := by
  apply Real.sqrt_pos.mpr
  have hw : 0 < d.weight * 2 := mul_pos d.positive two_pos
  rcases mul_pos_iff.mp h with ⟨hm,ha⟩ | ⟨hm,ha⟩
  · exact div_pos ha (mul_pos hm hw)
  · exact div_pos_of_neg_of_neg ha (mul_neg_of_neg_of_pos hm hw)

theorem groupScale_norm (h : 0 < (∑ i ∈ S, d.Q i) * a) :
    (∑ i ∈ S, d.Q i) * (d.weight * 2) * (groupScale d S a)^2 = a := by
  have he := groupScale_pos h
  have hn := mul_ne_zero (left_ne_zero_of_mul h.ne') (mul_ne_zero d.positive.ne' two_ne_zero)
  rw [groupScale,Real.sq_sqrt (Real.sqrt_pos.mp he).le,mul_div_cancel₀ _ hn]

def groupTag (d : Model ι) (S : Finset ι) (a : ℝ) (p : DiracSpinor) (t : ℝ)
    (i : ι) : IsoSpinor :=
  phase (d.Q i) t • tagged ((groupScale d S a : ℂ) • p)

theorem groupTag_zero (d : Model ι) (S : Finset ι) (a t : ℝ) (i : ι) :
    groupTag d S a 0 t i = 0 := by
  rw [groupTag,smul_zero,tagged_zero,smul_zero]

theorem groupTag_neutral (d : Model ι) (S : Finset ι) (a : ℝ)
    (p : DiracSpinor) (t : ℝ) (i : ι) : charge (groupTag d S a p t i) = 0 :=
  tagged_charge ((phase_character (d.Q i)).unitary t) _

theorem groupTag_sum (h : 0 < (∑ i ∈ S, d.Q i) * a) (p : DiracSpinor) (t : ℝ) :
    d.weight * ∑ i ∈ S, d.Q i * jrDensity (groupTag d S a p t i) = a * diracDensity p := by
  have he (i : ι) : jrDensity (groupTag d S a p t i) =
      2 * ((groupScale d S a)^2 * diracDensity p) := by
    rw [groupTag,tagged_density ((phase_character (d.Q i)).unitary t),scaled_spin_density]
  simp only [he,← Finset.sum_mul]
  linear_combination diracDensity p * groupScale_norm h

theorem groupTag_read (h : 0 < (∑ i ∈ S, d.Q i) * a) {p v : DiracSpinor}
    {s t : ℝ} {i : ι} (he : groupTag d S a p s i = groupTag d S a v t i) :
    p = v ∧ (p ≠ 0 → phase (d.Q i) s = phase (d.Q i) t) := by
  have hn : (groupScale d S a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (groupScale_pos h).ne'
  obtain ⟨hp,hv⟩ := tagged_injective ((phase_character (d.Q i)).unitary s)
    ((phase_character (d.Q i)).unitary t) he
  exact ⟨(smul_right_inj hn).mp hp,fun hne => hv (smul_ne_zero hn hne)⟩

end SeedCore.V5.ChargeC

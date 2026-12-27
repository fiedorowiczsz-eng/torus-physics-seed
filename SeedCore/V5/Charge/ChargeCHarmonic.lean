import SeedCore.V5.Charge.ChargeCFrequency
import SeedCore.V5.Unification.UniData
import SeedCore.L5_DiracMaxwellTwoSpecies

/-!
# Składowa prądu przy zadanym kwadracie ładunku

Dwa różniczkowania mnożą każdą składową przez −Qᵢ². Różniczkujemy
tylko znane funkcje łącza, bez zakładania liniowości ani gładkości
przekształcenia spinorów.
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

variable {ι : Type} [Fintype ι] {Q w : ι → ℝ} {Z : ι → ℂ} {q b : ℝ} {z : ℂ}

theorem signal_derivative (h : ∀ t, (∑ i, w i * linkSignal (Q i) (Z i) t) =
    b * linkSignal q z t) (t : ℝ) :
    (∑ i, w i * ((Q i)^2 * linkCosine (Q i) (Z i) t)) = b * (q^2 * linkCosine q z t) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (linkSignal_rate (Q i) (Z i) t).const_mul (w i)
  rw [funext h] at hd
  exact hd.unique ((linkSignal_rate q z t).const_mul b)

theorem signal_powers (h : ∀ t, (∑ i, w i * linkSignal (Q i) (Z i) t) =
    b * linkSignal q z t) (n : ℕ) (t : ℝ) :
    (∑ i, ((Q i ^ 2)^n * w i) * linkSignal (Q i) (Z i) t) =
      ((q^2)^n * b) * linkSignal q z t := by
  induction n generalizing t with
  | zero => simpa only [pow_zero,one_mul] using h t
  | succ n ih =>
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((linkCosine_rate (Q i) (Z i) t).const_mul (Q i ^ 2)).const_mul ((Q i ^ 2)^n * w i)
    rw [funext (signal_derivative ih)] at hd
    have hh := hd.unique (((linkCosine_rate q z t).const_mul (q^2)).const_mul ((q^2)^n * b))
    simp only [mul_neg,Finset.sum_neg_distrib,neg_inj] at hh
    simp only [pow_succ]
    convert hh using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

theorem signal_select (hq : q ≠ 0) (h : ∀ t, (∑ i, w i * linkSignal (Q i) (Z i) t) =
    b * linkSignal q z t) :
    (∑ i, if (Q i)^2 = q^2 then w i * (Z i).re else 0) = b * z.re := by
  have he (n : ℕ) : (∑ i, ((Q i)^2)^n * (Q i ^ 2 * (w i * (Z i).re))) =
      (q^2)^n * (q^2 * (b * z.re)) := by
    have hh := signal_derivative (signal_powers h n) 0
    simp only [linkCosine,(phase_character _).start,star_one,one_mul] at hh
    convert hh using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  rw [← isolate_atom _ _ _ _ _ he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases hi : (Q i)^2 = q^2 <;> simp [hi]

end SeedCore.V5.ChargeC

import SeedCore.V5.Charge.ChargeCCharacter

/-!
# Wyłuskanie rzeczywistej części amplitudy z prądu

Dla niezależnego parametru t na jednym łączu prąd jest sumą
skończenie wielu składowych o częstościach Qᵢ. Pochodne nieparzyste
w zerze dają momenty względem Qᵢ². Równość wszystkich momentów
z pojedynczą częstością q ≠ 0 wyznacza sumę rzeczywistych części
amplitud dokładnie w smakach Qᵢ² = q². Wartości pozostałych
ładunków i ich krotności mogą być dowolne.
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

variable {ι : Type}

/-- Wystarczy odjąć od następnego momentu poprzedni pomnożony
przez jedną z niepasujących wartości. -/
theorem isolate_atom (S : Finset ι) (x y : ι → ℝ) (a b : ℝ)
    (h : ∀ n : ℕ, (∑ i ∈ S, (x i)^n * y i) = a^n * b) :
    (∑ i ∈ S, if x i = a then y i else 0) = b := by
  classical
  induction S using Finset.induction_on generalizing y b with
  | empty => simpa using h 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi] at h ⊢
    by_cases he : x i = a
    · rw [ite_eq_left he]
      have ht : ∀ n : ℕ, (∑ j ∈ S, (x j)^n * y j) = a^n * (b-y i) := by
        intro n
        rw [mul_sub]
        simpa only [he] using eq_sub_of_add_eq' (h n)
      rw [ih _ _ ht]
      ring
    · rw [ite_eq_right he,zero_add]
      have ht (n : ℕ) : (∑ j ∈ S, (x j)^n * ((x j - x i) * y j)) =
          a^n * ((a - x i) * b) := by
        have hh (j : ι) : (x j)^n * ((x j - x i) * y j) =
            (x j)^(n+1)*y j - x i * ((x j)^n * y j) := by rw [pow_succ]; ring
        simp only [hh,Finset.sum_sub_distrib,← Finset.mul_sum]
        have h₁ := h (n+1)
        rw [pow_succ,pow_succ] at h₁
        linear_combination h₁ - x i * h n
      apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm he))
      rw [← ih _ _ ht,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases hj : x j = a <;> simp [hj]

def linkSignal (a : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  a * (Complex.I * (star (phase a t) * z)).re

def linkCosine (a : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  (star (phase a t) * z).re

theorem linkSignal_rate (a : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (linkSignal a z) (a^2 * linkCosine a z t) t := by
  have hd := (((phase_rate a t).star.mul_const z).const_mul Complex.I)
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul a).congr_deriv ?_
  simp only [Complex.reCLM_apply,linkCosine,star_mul',Complex.star_def,Complex.conj_I,
    Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im]
  ring

theorem linkCosine_rate (a : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (linkCosine a z) (-linkSignal a z t) t := by
  have hd := (phase_rate a t).star.mul_const z
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  simp only [Complex.reCLM_apply,linkSignal,star_mul',Complex.star_def,Complex.conj_I,
    Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im]
  ring

end SeedCore.V5.ChargeC

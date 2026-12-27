import SeedCore.V5.Charge.ChargeCFlavourBonds
import SeedCore.V5.Charge.ChargeCRealBound
import SeedCore.L5_DiracMaxwellTwoSpecies

/-!
# Iloczyn rzeczywisty wszystkich smaków i rzut na Qᵢ² = q²

Oszacowanie przez sumę kwadratów norm zachowuje informację
o przypadku równości. Wtedy również część niewidoczna w projekcji
na wybraną częstość musi być zerowa.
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

open SeedCore.L5_EmbeddedJRMaxwell (jrInner_conj)

variable {ι : Type}

def pickCharge (Q : ι → ℝ) (q : ℝ) (X : Multiplet ι) : Multiplet ι :=
  fun i => if (Q i)^2 = q^2 then X i else 0

def fibrePair [Fintype ι] (X Y : Multiplet ι) : ℝ :=
  ∑ i, (jrInner (X i) (Y i)).re

variable [Fintype ι]

theorem fibre_self (X : Multiplet ι) : fibrePair X X = ∑ i, jrDensity (X i) := by
  simp only [fibrePair,jrInner_self,Complex.ofReal_re]

theorem fibre_nonneg (X : Multiplet ι) : 0 ≤ fibrePair X X := by
  rw [fibre_self]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => spin_nonneg _

theorem fibre_zero (X : Multiplet ι) : fibrePair X X = 0 ↔ X = 0 := by
  have hn (i : ι) : 0 ≤ jrDensity (X i) :=
    Finset.sum_nonneg fun j _ => spin_nonneg (X i j)
  rw [fibre_self,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
  constructor
  · intro h
    exact funext fun i => (density_zero_iff _).mp (h i (Finset.mem_univ _))
  · rintro rfl i _
    exact (density_zero_iff _).mpr rfl

theorem fibre_symm (X Y : Multiplet ι) : fibrePair X Y = fibrePair Y X := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← jrInner_conj,Complex.star_def,Complex.conj_re]

theorem fibre_add (X Y Z : Multiplet ι) :
    fibrePair (X+Y) Z = fibrePair X Z + fibrePair Y Z := by
  simp only [fibrePair,Pi.add_apply,real_pair_add,Finset.sum_add_distrib]

theorem fibre_scale (t : ℝ) (X Y : Multiplet ι) :
    fibrePair (t • X) Y = t * fibrePair X Y := by
  simp only [fibrePair,Pi.smul_apply,real_pair_scale,Finset.mul_sum]

theorem fibre_sub (X Y Z : Multiplet ι) :
    fibrePair (X-Y) Z = fibrePair X Z - fibrePair Y Z := by
  rw [fibre_symm,fibre_symm X,fibre_symm Y]
  simp only [fibrePair,Pi.sub_apply,jr_sub,Complex.sub_re,Finset.sum_sub_distrib]

theorem fibre_pick (Q : ι → ℝ) (q : ℝ) (X Y : Multiplet ι) :
    fibrePair (pickCharge Q q X) Y =
      ∑ i, if (Q i)^2 = q^2 then (jrInner (X i) (Y i)).re else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (Q i)^2 = q^2
  · rw [pickCharge,ite_eq_left h,ite_eq_left h]
  · simp [pickCharge,h,jrInner,diracInner,pairInner]

theorem fibre_pick_le (Q : ι → ℝ) (q : ℝ) (X : Multiplet ι) :
    fibrePair (pickCharge Q q X) (pickCharge Q q X) ≤ fibrePair X X := by
  rw [fibre_self,fibre_self]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : (Q i)^2 = q^2
  · rw [pickCharge,ite_eq_left h]
  · rw [pickCharge,ite_eq_right h,(density_zero_iff _).mpr rfl]
    exact Finset.sum_nonneg fun _ _ => spin_nonneg _

theorem fibre_gap (Q : ι → ℝ) (q : ℝ) (X Y : Multiplet ι) :
    fibrePair (pickCharge Q q X - Y) (pickCharge Q q X - Y) ≤
      fibrePair X X + fibrePair Y Y - 2 * fibrePair (pickCharge Q q X) Y := by
  rw [fibre_sub,fibre_symm _ (_ - _),fibre_sub,fibre_symm Y (_ - _),fibre_sub,
    fibre_symm Y (pickCharge Q q X)]
  linarith only [fibre_pick_le Q q X]

end SeedCore.V5.ChargeC

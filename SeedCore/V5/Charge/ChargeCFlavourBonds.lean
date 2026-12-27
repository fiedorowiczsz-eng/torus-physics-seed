import SeedCore.V5.Charge.ChargeCVariation

/-!
# Wydzielenie pojedynczego łącza w modelu z wieloma smakami

Rozważamy dwa dowolne pola fermionowe mające tę samą energię dla
wszystkich fizycznych łączy przy ustalonym Φ i zerowym A. Ich sumy
rzeczywistych amplitud na każdej krawędzi muszą być jednakowe.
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

variable {ι : Type}

abbrev Multiplet (ι : Type) := ι → IsoSpinor

def bondSum [Fintype ι] (r : ℝ) (a : Fin 3) (X Y : Multiplet ι) : ℝ :=
  ∑ i, (jrBond r a 1 (X i) (Y i)).re

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model ι}
variable {Φ : Scalar n} {Ψ Z : ι → DoubletField n}

/-- W obu trybach cała zależność od U w części z materią znajduje
się w członie JR z zerową Yukawą. -/
theorem matter_formula (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n)
    (Ψ : ι → DoubletField n) (i : ι) :
    matterTerm d ((U,Φ),A,Ψ) i =
      jrEnergy d.c.m d.c.r 0 (productLinks (d.Q i) U A) (asMatrices Φ) (Ψ i) +
        ∑ x, (jrInner (Ψ i x) (onsiteY d.mode (d.y i) (Φ x) (Ψ i x))).re := by
  simp only [matterTerm,spinH,linksAt,parallel_product,op,Pi.add_apply,jrInner_add,
    Complex.add_re,Finset.sum_add_distrib,jrEnergy]

theorem flip_matter (d : Model ι) (Φ : Scalar n) (Ψ : ι → DoubletField n)
    (a : Fin 3) (x : Sites n) (i : ι) :
    matterTerm d ((replaceLink (fun _ _ => 1) a x (-1),Φ),0,Ψ) i =
      matterTerm d (((fun _ _ => 1),Φ),0,Ψ) i -
        2 * (jrBond d.c.r a 1 (Ψ i x) (Ψ i (after a x))).re := by
  rw [matter_formula,matter_formula,product_zero_field,product_zero_field,flip_energy]
  ring

variable [Fintype ι]

theorem matter_sum_eq
    (he : ∀ U : Links n, (∀ a x, IsSU2Mat (U a x)) →
      vEnergy d ((U,Φ),0,Ψ) = vEnergy d ((U,Φ),0,Z))
    (U : Links n) (hu : ∀ a x, IsSU2Mat (U a x)) :
    (∑ i, matterTerm d ((U,Φ),0,Ψ) i) = ∑ i, matterTerm d ((U,Φ),0,Z) i := by
  have hh := he U hu
  simp only [vEnergy,bare] at hh
  exact mul_left_cancel₀ d.positive.ne' (add_left_cancel hh)

theorem bond_sum_eq
    (he : ∀ U : Links n, (∀ a x, IsSU2Mat (U a x)) →
      vEnergy d ((U,Φ),0,Ψ) = vEnergy d ((U,Φ),0,Z))
    (a : Fin 3) (x : Sites n) :
    bondSum d.c.r a (fun i => Ψ i x) (fun i => Ψ i (after a x)) =
      bondSum d.c.r a (fun i => Z i x) (fun i => Z i (after a x)) := by
  have hu : ∀ b y, IsSU2Mat (replaceLink (n := n) (fun _ _ => 1) a x (-1) b y) := by
    intro b y
    unfold replaceLink
    split_ifs
    · exact negative_su2 identity_su2
    all_goals exact identity_su2
  have h := matter_sum_eq he _ hu
  have ht := matter_sum_eq he (fun _ _ => 1) (fun _ _ => identity_su2)
  simp only [flip_matter,Finset.sum_sub_distrib,← Finset.mul_sum,ht] at h
  unfold bondSum
  linarith only [h]

end SeedCore.V5.ChargeC

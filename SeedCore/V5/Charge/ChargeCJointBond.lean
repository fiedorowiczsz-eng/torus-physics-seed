import SeedCore.V5.Charge.ChargeCHiggsLink
import SeedCore.V5.Charge.ChargeCLocalUnique

/-!
# Rozdzielenie fermionów i Higgsa bez założenia rozdzielności działania

Badamy pełną energię Product. W węźle dopuszczamy jedną funkcję
na parze (Higgs, wszystkie fermiony). Porównanie trzech możliwych
zamian jednego łącza z identycznością wykrywa część fermionową,
a po jej odtworzeniu także część skalarną.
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

variable {ι : Type} {n : Fin 3 → ℕ}

abbrev Fibre (ι : Type) := Color × Multiplet ι

def bondGap [Fintype ι] (r : ℝ) (a : Fin 3) (G : Mat2) (X Y : Multiplet ι) : ℝ :=
  ∑ i, ((jrBond r a G (X i) (Y i)).re - (jrBond r a 1 (X i) (Y i)).re)

def fibreGap [Fintype ι] (d : Model ι) (a : Fin 3) (G : Mat2) (X Y : Fibre ι) : ℝ :=
  scalarGap G X.1 Y.1 + d.weight * bondGap d.c.r a G X.2 Y.2

theorem flip_gap [Fintype ι] (r : ℝ) (a : Fin 3) (X Y : Multiplet ι) :
    bondGap r a (-1) X Y = -2 * bondSum r a X Y := by
  rw [bondGap,bondSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : jrBond r a (-1) (X i) (Y i) = -jrBond r a 1 (X i) (Y i) := by
    rw [jrBond,jrBond,act_negative,← neg_one_smul ℂ (isoActSpinor _ _),jrInner_smul,neg_one_mul]
  rw [he,Complex.neg_re]
  ring

variable [∀ b, NeZero (n b)]

theorem matter_single (d : Model ι) (Φ : Scalar n) (Ψ : ι → DoubletField n)
    (a : Fin 3) (z : Sites n) (G : Mat2) (i : ι) :
    matterTerm d ((singleLink a z G,Φ),0,Ψ) i -
      matterTerm d (((fun _ _ => 1),Φ),0,Ψ) i =
        (jrBond d.c.r a G (Ψ i z) (Ψ i (after a z))).re -
          (jrBond d.c.r a 1 (Ψ i z) (Ψ i (after a z))).re := by
  rw [matter_formula,matter_formula,product_zero_field,product_zero_field,singleLink,
    jrEnergy_replace,bondAt]
  ring

variable [Fintype ι] {d : Model ι}

def jointEnergy (d : Model ι) (U : Links n) (A : LinkArray n) (W : Sites n → Fibre ι) : ℝ :=
  vEnergy d ((U,fun z => (W z).1),A,fun i z => (W z).2 i)

theorem joint_single (d : Model ι) (a : Fin 3) (z : Sites n) (G : Mat2)
    (W : Sites n → Fibre ι) :
    jointEnergy d (singleLink a z G) 0 W - jointEnergy d (fun _ _ => 1) 0 W =
      wilson (singleLink a z G) - wilson (n := n) (fun _ _ => 1) +
        fibreGap d a G (W z) (W (after a z)) := by
  let Φ : Scalar n := fun y => (W y).1
  let Ψ : ι → DoubletField n := fun i y => (W y).2 i
  have he : (∑ i, matterTerm d ((singleLink a z G,Φ),0,Ψ) i) -
      (∑ i, matterTerm d (((fun _ _ => 1),Φ),0,Ψ) i) =
      bondGap d.c.r a G (W z).2 (W (after a z)).2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => matter_single d Φ Ψ a z G i
  have hs := spatial_single a z G Φ
  simp only [jointEnergy,vEnergy,bare,bosonic,fibreGap]
  unfold Φ Ψ at he
  unfold Φ at hs
  linear_combination hs + d.weight * he

def JointPinned (d : Model ι) (F : Sites n → Fibre ι → Fibre ι) : Prop :=
  ∀ U, TrialLinks U → ∀ W : Sites n → Fibre ι,
    jointEnergy d U 0 (fun z => F z (W z)) = jointEnergy d U 0 W

variable {F : Sites n → Fibre ι → Fibre ι}

theorem JointPinned.gap (h : JointPinned d F) (a : Fin 3) (z : Sites n)
    {G : Mat2} (hg : TrialMatrix G) (W : Sites n → Fibre ι) :
    fibreGap d a G (F z (W z)) (F (after a z) (W (after a z))) =
      fibreGap d a G (W z) (W (after a z)) := by
  have he := congrArg₂ (· - ·)
    (h _ (Or.inr ⟨a,z,G,hg,rfl⟩) W) (h (fun _ _ => 1) (Or.inl rfl) W)
  rw [joint_single,joint_single] at he
  exact add_left_cancel he

theorem JointPinned.spin (h : JointPinned d F) (a : Fin 3) (z : Sites n)
    (W : Sites n → Fibre ι) :
    bondSum d.c.r a (F z (W z)).2 (F (after a z) (W (after a z))).2 =
      bondSum d.c.r a (W z).2 (W (after a z)).2 := by
  have he := h.gap a z (G := -1) (Or.inl rfl) W
  simp only [fibreGap,scalar_gap_flip,flip_gap,zero_add] at he
  exact mul_left_cancel₀ (neg_ne_zero.mpr two_ne_zero) (mul_left_cancel₀ d.positive.ne' he)

end SeedCore.V5.ChargeC

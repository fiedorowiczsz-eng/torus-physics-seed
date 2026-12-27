import SeedCore.V5.Charge.ChargeCJointVacuum

/-!
# Odczytanie prostej i długości Higgsa z energii na pętli

Przez zmianę znaku macierzy łącza usuwamy fermionowy wkład do
porównania energii. Gdy oba końce to ten sam węzeł, otrzymujemy
funkcję G ↦ ‖G A G† − A‖². Określa ona rzeczywisty Higgs do znaku.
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
open scoped Matrix.Norms.Frobenius

theorem scalar_cost_zero {G : Mat2} (hg : IsSU2Mat G) (A : Color) :
    scalarCost G A A = 0 ↔ G * A.val = A.val * G := by
  rw [scalarCost,trPair_norm,← adjoint_axis_fixed hg A]
  have he : adj (adjoint_unitary hg) A = A ↔ G * A.val * Gᴴ = A.val :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [he]
  simp [sub_eq_zero]

theorem scalar_cost_scale (G : Mat2) (A : Color) (a : ℝ) :
    scalarCost G (a • A) (a • A) = a^2 * scalarCost G A A := by
  rw [scalarCost,scalarCost,Submodule.coe_smul,Matrix.mul_smul,Matrix.smul_mul,
    ← smul_sub,conjTranspose_smul,star_trivial,trPair_smul_left,trPair_smul]
  ring

theorem self_cost_sign {A B : Color}
    (h : ∀ G, IsSU2Mat G → scalarCost G B B = scalarCost G A A) :
    B = A ∨ B = -A := by
  obtain ⟨a,M,hM,hs,hA⟩ := generator_unit_axis (K := A.val) A.property
  let L : Color := ⟨M,hM⟩
  have hl : L.val * L.val = 1 := hs
  have hL : L ≠ 0 := by
    intro hn
    have e := unit_axis_trace hl
    rw [hn] at e
    simp [trPair] at e
  have hx : A = a • L := Subtype.ext (hA.trans (Complex.coe_smul a L.val))
  have hg : IsSU2Mat (Complex.I • L.val) := by
    simpa [turn] using turn_su2 L.property hl (Real.pi / 2)
  have he : (Complex.I • L.val) * B.val = B.val * (Complex.I • L.val) := by
    rw [← scalar_cost_zero hg,h _ hg,hx,scalar_cost_scale]
    have hz : scalarCost (Complex.I • L.val) L L = 0 := by
      rw [scalar_cost_zero hg,Matrix.smul_mul,Matrix.mul_smul]
    rw [hz,mul_zero]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_right_inj Complex.I_ne_zero] at he
  let b := trPair L.val B.val
  have hy : B = b • L := parallel_to_axis _ _ hl he
  obtain ⟨G,hG,hn⟩ := probe_moves_axis hL
  have hne : scalarCost G L L ≠ 0 := by
    rw [ne_eq,scalar_cost_zero hG.physical,← adjoint_axis_fixed hG.physical L]
    exact fun e => hn (congrArg Subtype.val e)
  have hb := h G hG.physical
  rw [hy,hx,scalar_cost_scale,scalar_cost_scale] at hb
  have hba : (b - a) * (b + a) = 0 := by linear_combination mul_right_cancel₀ hne hb
  rw [hy,hx]
  rcases mul_eq_zero.mp hba with ha | ha
  · exact Or.inl (congrArg (· • L) (sub_eq_zero.mp ha))
  · exact Or.inr ((congrArg (· • L) (eq_neg_of_add_eq_zero_left ha)).trans
      (_root_.neg_smul a L))

variable {ι : Type} [Fintype ι]

theorem bond_reflection (r : ℝ) (a : Fin 3) (G : Mat2) (X Y : Multiplet ι) :
    bondGap r a G X Y + bondGap r a (-G) X Y = bondGap r a (-1) X Y := by
  rw [flip_gap,bondGap,bondGap,← Finset.sum_add_distrib,bondSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : jrBond r a (-G) (X i) (Y i) = -jrBond r a G (X i) (Y i) := by
    rw [jrBond,jrBond,act_negative,← neg_one_smul ℂ (isoActSpinor _ _),jrInner_smul,neg_one_mul]
  rw [he,Complex.neg_re]
  ring

theorem joint_reflection (d : Model ι) (a : Fin 3) (G : Mat2) (X Y : Fibre ι) :
    fibreGap d a G X Y + fibreGap d a (-G) X Y - fibreGap d a (-1) X Y =
      2 * scalarGap G X.1 Y.1 := by
  have he : scalarGap (-G) X.1 Y.1 = scalarGap G X.1 Y.1 := by
    simp [scalarGap,scalarCost]
  rw [fibreGap,fibreGap,fibreGap,he,scalar_gap_flip,← bond_reflection d.c.r a G]
  ring

end SeedCore.V5.ChargeC

import SeedCore.V5.LiePotential.BchASeparation
import SeedCore.V5.LiePotential.BchAAlternating

/-!
# Zakaz aproksymacji zamknięcia w trzech przypadkach

Nie zakładamy ograniczoności logarytmów ani zbieżności ich wyborów.
W każdym przypadku konkretny składnik rotacji ma niezmienny rzut
różny od jedynki, a człon kompensujący leży w innym centralizatorze.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

variable {q : ℝ} {U V W J : Mat2}

def SmallSquare (q : ℝ) (U V R S : Mat2) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ A B C D : Color, q^2 * lengthSq (A+B-C-D) < d ∧
    link q A = U ∧ link q B = V ∧ link q C = R ∧ link q D = S

theorem small_product (hu : IsSU2Mat U) (hw : IsSU2Mat W)
    (hp : U * V = W * W) (hn : ¬ Commute U (U * V)) : ¬ SmallSquare q U V W W := by
  intro h
  have hm : U ≠ 1 := fun e => hn (by rw [e]; exact Commute.one_left _)
  have hv : IsUnitaryMat (U * V) := hp.symm ▸ adjoint_unitary (su2_mul hw hw)
  obtain ⟨d,hd,hs⟩ := separated_axis hu hv hn hm
  obtain ⟨A,B,C,D,hlt,hA,hB,hC,hD⟩ := h (d/2) (by positivity)
  have ha := self_commutes_link q A
  rw [hA] at ha
  have he := hs q A ha hA
  have hb : defect (U * V) A ≤ 2 * lengthSq (A+B-C-D) := by
    rw [hp]
    exact split_bound hA hB hC hD hp (adjoint_unitary (su2_mul hw hw))
  have hl := he.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg q))
  linarith

theorem small_repeated (hu : IsSU2Mat U) (hw : IsSU2Mat W)
    (he : U * U = -1) (hn : ¬ Commute U W) : ¬ SmallSquare q U U W W := by
  intro h
  obtain ⟨d,hd,hs⟩ := separated_axis hu (adjoint_unitary hw) hn (Ne.symm one_ne_minus)
  obtain ⟨A,B,C,D,hlt,hA,hB,hC,hD⟩ := h (d/2) (by positivity)
  have ha := self_commutes_link q A
  have hb := self_commutes_link q B
  have hc := self_commutes_link q C
  have hd' := self_commutes_link q D
  rw [hA] at ha
  rw [hB] at hb
  rw [hC] at hc
  rw [hD] at hd'
  have ns : ¬ IsSign U := by
    rintro (rfl | rfl)
    · exact hn (Commute.one_left _)
    · exact hn (Commute.one_left _).neg_left
  have hm : link q (A+B) = -1 := by
    rw [link_add q (centralizer_commutative hu ns ha hb),hA,hB,he]
  have hl := hs q (A+B) (ha.add_left hb) hm
  have ht := defect_stable (adjoint_unitary hw) (A+B) (-(C+D)) (hc.add_left hd').neg_left
  rw [show A+B + -(C+D) = A+B-C-D by abel] at ht
  have hle := hl.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg q))
  linarith

theorem small_crossing (hu : IsSU2Mat U) (hj : IsSU2Mat J)
    (hne : ¬ Commute U J) (hn : ¬ IsSign J) : ¬ SmallSquare q U Jᴴ U J := by
  intro h
  have hw : Jᴴ * Jᴴ ≠ 1 := by
    intro e
    have hh := congrArg (fun M => J * M) e
    apply distinct_inverse hj hn
    simpa only [← Matrix.mul_assoc,hj.2.1,Matrix.one_mul,Matrix.mul_one] using hh.symm
  obtain ⟨d,hd,hs⟩ := separated_axis hj (adjoint_unitary hu) (fun h => hne h.symm) hw
  obtain ⟨A,B,C,D,hlt,hA,hB,hC,hD⟩ := h (d/2) (by positivity)
  have ha := self_commutes_link q A
  have hb := self_commutes_link q B
  have hc := self_commutes_link q C
  have hd' := self_commutes_link q D
  rw [hA] at ha
  rw [hB] at hb
  rw [hC] at hc
  rw [hD] at hd'
  have hb' : Commute B.val J := by
    have e := congrArg Matrix.conjTranspose hb.eq.symm
    change B.val * J = J * B.val
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,herm] using e
  have hm : link q (B-D) = Jᴴ * Jᴴ := by
    rw [sub_eq_add_neg,link_add (A := B) (B := -D) q
      (centralizer_commutative hj hn hb' hd').neg_right,hB,link_neg_eq,hD]
  have hl := hs q (B-D) (hb'.sub_left hd') hm
  have ht := defect_stable (adjoint_unitary hu) (B-D) (A-C) (ha.sub_left hc)
  rw [show B-D + (A-C) = A+B-C-D by abel] at ht
  have hle := hl.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg q))
  linarith

end SeedCore.V5.BchA

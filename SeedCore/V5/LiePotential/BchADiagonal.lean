import SeedCore.V5.LiePotential.BchAClosed
import SeedCore.V5.LiePotential.BchAOffAxis
import SeedCore.V5.LiePotential.BchALocal

/-!
# Równość ram na przekątnych

Jeżeli różnica ram między przeciwległymi wierzchołkami leży poza centrum,
jeden z dwóch czynników można obrać nieprzemiennie z nią. Gdy różnica
wynosi −I, używamy dwóch nieprzemiennych pierwiastków kwadratowych −I.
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

variable {q : ℝ} {G H K L U W : Mat2}

theorem diagonal_sign (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hk : IsSU2Mat K) (hl : IsSU2Mat L) (h : ClosedSquare q G H K L) :
    IsSign (G * Lᴴ) := by
  by_contra hn
  have hp := su2_mul hg (su2_dagger hl)
  obtain ⟨u,hu,t,ht,he⟩ := noncentral_hopf hp (fun e => hn (.inl e)) (fun e => hn (.inr e))
  obtain ⟨v,hv,hv'⟩ := transverse_axis hu
  let U := hopfRot (Real.pi / 2) v
  let W := hopfRot (t/2) u
  have hw : W * W = G * Lᴴ := by
    rw [he,show W = hopfRot (t/2) u from rfl,hopf_add hu,add_halves]
  have hU : ¬ Commute U (G * Lᴴ) := by
    rw [he,commute_hopf_iff hu ht]
    intro hc
    exact hv' ((commute_hopf_iff hv (by simp : Real.sin (Real.pi / 2) ≠ 0) _).mp hc.symm)
  obtain ⟨A,B,C,D,hAB,hA,hB,hC,hD⟩ := diagonal_test hq hg hh hk h (hopf_su2 hv (Real.pi / 2))
      (hopf_su2 hu (t/2)) hw
  have hn' : ¬ Commute U (link q B) := by
    intro hc
    apply hU
    rw [← hB]
    exact (Commute.refl U).mul_right hc
  exact split_obstruction hA rfl hC hD (hB.trans hw.symm) hn' hAB

theorem repeated_root {A B C D : Color} (hp : A+B = C+D)
    (ha : link q A = U) (hb : U * link q B = -1)
    (hc : link q C = W) (hd : link q D = W)
    (hu : U * U = -1) (hn : ¬ Commute U W) : False := by
  have hU : IsSU2Mat U := ha ▸ link_su2 q A
  have hB : link q B = U := by
    have e := congrArg (fun M => Uᴴ * M) (hb.trans hu.symm)
    simpa only [← Matrix.mul_assoc,hU.1,Matrix.one_mul] using e
  have hA := self_commutes_link q A
  have hB' := self_commutes_link q B
  have hC := self_commutes_link q C
  have hD := self_commutes_link q D
  rw [ha] at hA
  rw [hB] at hB'
  rw [hc] at hC
  rw [hd] at hD
  have hz : A+B = 0 := by
    apply common_zero hU hn
    · exact hA.add_left hB'
    · rw [hp]
      exact hC.add_left hD
  have ns : ¬ IsSign U := by
    rintro (rfl | rfl)
    · exact hn (Commute.one_left _)
    · exact hn (Commute.one_left _).neg_left
  have he := link_add q (centralizer_commutative hU ns hA hB')
  rw [hz,link_zero,ha,hB,hu] at he
  exact one_ne_minus he

theorem square_diagonal (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hk : IsSU2Mat K) (hl : IsSU2Mat L) (h : ClosedSquare q G H K L) : G = L := by
  rcases diagonal_sign hq hg hh hk hl h with h₁ | h₂
  · have he := congrArg (fun M => M * L) h₁
    simpa only [Matrix.mul_assoc,hl.1,Matrix.mul_one,Matrix.one_mul] using he
  have hs {u : SeedPair} (hu : normSq u = 1) :
      hopfRot (Real.pi/2) u * hopfRot (Real.pi/2) u = -1 := by
    rw [hopf_add hu,add_halves]
    simp [hopfRot]
  obtain ⟨A,B,C,D,hp,hA,hB,hC,hD⟩ := diagonal_test hq hg hh hk h
    (hopf_su2 north_unit (Real.pi/2)) (hopf_su2 tilt_unit _) ((hs tilt_unit).trans h₂.symm)
  exact (repeated_root hp hA (hB.trans h₂) hC hD (hs north_unit)
    (rotations_noncommute (by simp) (by simp))).elim

end SeedCore.V5.BchA

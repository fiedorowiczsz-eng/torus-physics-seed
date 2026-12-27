import SeedCore.V5.LiePotential.BchALimits

/-!
# Przybliżone zamykanie na pojedynczym kwadracie

Wariant z infimum kosztu równym zero. W kolejnych próbach wolno
zmieniać wszystkie cztery liczby gałęzi bez żadnego ograniczenia.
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

variable {q : ℝ} {G H K L U V W T : Mat2}

def ApproxSquare (q : ℝ) (G H K L : Mat2) : Prop :=
  ∀ P Q R S : Color, Commute P.val Q.val → Commute P.val R.val →
    Commute Q.val S.val → Commute R.val S.val →
    SmallSquare q (G * link q (Q-P) * Hᴴ) (H * link q (S-Q) * Lᴴ)
      (K * link q (S-R) * Lᴴ) (G * link q (R-P) * Kᴴ)

theorem small_flip (h : SmallSquare q U V W T) : SmallSquare q Uᴴ T Wᴴ V := by
  intro d hd
  obtain ⟨A,B,C,D,hlt,hA,hB,hC,hD⟩ := h d hd
  refine ⟨-A,D,-C,B,?_,by rw [link_neg_eq,hA],hD,by rw [link_neg_eq,hC],hB⟩
  rw [show -A+D- -C-B = -(A+B-C-D) by abel,lengthSq_neg]
  exact hlt

theorem approx_flip (h : ApproxSquare q G H K L) : ApproxSquare q H G L K := by
  intro P Q R S hpq hpr hqs hrs
  have he := small_flip (h Q P S R hpq.symm hqs hpr hrs.symm)
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,← link_neg_eq,neg_sub,
    Matrix.mul_assoc] using he

theorem approx_diagonal_test (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hk : IsSU2Mat K) (h : ApproxSquare q G H K L) (hu : IsSU2Mat U) (hw : IsSU2Mat W)
    (hs : W * W = G * Lᴴ) : ∃ V, U * V = G * Lᴴ ∧ SmallSquare q U V W W := by
  obtain ⟨Q,hQ⟩ := choose_endpoint hq hg hh hu
  obtain ⟨R,hR⟩ := choose_endpoint hq hg hk hw
  have he := h 0 Q R 0 (Commute.zero_left _) (Commute.zero_left _)
    (Commute.zero_right _) (Commute.zero_right _)
  have hc : K * link q (-R) * Lᴴ = W := by
    have e : W * (K * link q (-R) * Lᴴ) = W * W := by rw [hs,← hR,opposite_product q G L hk]
    have e' := congrArg (fun M => Wᴴ * M) e
    simpa only [← Matrix.mul_assoc,hw.1,Matrix.one_mul] using e'
  simp only [sub_zero,zero_sub,hQ,hR,hc] at he
  exact ⟨H * link q (-Q) * Lᴴ,by rw [← hQ,opposite_product q G L hh],he⟩

theorem approx_diagonal_sign (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hk : IsSU2Mat K) (hl : IsSU2Mat L) (h : ApproxSquare q G H K L) :
    IsSign (G * Lᴴ) := by
  by_contra hn
  have hp := su2_mul hg (su2_dagger hl)
  obtain ⟨u,hu,t,ht,he⟩ := noncentral_hopf hp (fun e => hn (.inl e)) (fun e => hn (.inr e))
  obtain ⟨v,hv,hv'⟩ := transverse_axis hu
  have hw : hopfRot (t/2) u * hopfRot (t/2) u = G * Lᴴ := by rw [he,hopf_add hu,add_halves]
  obtain ⟨V,hV,hs⟩ := approx_diagonal_test hq hg hh hk h (hopf_su2 hv (Real.pi/2))
    (hopf_su2 hu (t/2)) hw
  refine small_product (hopf_su2 hv _) (hopf_su2 hu _) (hV.trans hw.symm) ?_ hs
  rw [hV,he,commute_hopf_iff hu ht]
  intro hc
  exact hv' ((commute_hopf_iff hv (by simp : Real.sin (Real.pi/2) ≠ 0) _).mp hc.symm)

theorem approx_diagonal (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hk : IsSU2Mat K) (hl : IsSU2Mat L) (h : ApproxSquare q G H K L) : G = L := by
  rcases approx_diagonal_sign hq hg hh hk hl h with h₁ | h₂
  · have he := congrArg (fun M => M * L) h₁
    simpa only [Matrix.mul_assoc,hl.1,Matrix.mul_one,Matrix.one_mul] using he
  have hs {u : SeedPair} (hu : normSq u = 1) :
      hopfRot (Real.pi/2) u * hopfRot (Real.pi/2) u = -1 := by
    rw [hopf_add hu,add_halves]
    simp [hopfRot]
  have hu := hopf_su2 north_unit (Real.pi/2)
  have hw := hopf_su2 tilt_unit (Real.pi/2)
  obtain ⟨V,hV,he⟩ := approx_diagonal_test hq hg hh hk h hu hw ((hs tilt_unit).trans h₂.symm)
  have hU : V = hopfRot (Real.pi/2) north := by
    have e := congrArg (fun M => (hopfRot (Real.pi/2) north)ᴴ * M)
      (hV.trans (h₂.trans (hs north_unit).symm))
    simpa only [← Matrix.mul_assoc,hu.1,Matrix.one_mul] using e
  rw [hU] at he
  exact (small_repeated hu hw (hs north_unit) (rotations_noncommute (by simp) (by simp)) he).elim

theorem approx_edge_sign (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hk : IsSU2Mat K) (hl : IsSU2Mat L) (h : ApproxSquare q G H K L) :
    IsSign (G * Hᴴ) := by
  have he := approx_diagonal hq hg hh hk hl h
  have hf := approx_diagonal hq hh hg hl hk (approx_flip h)
  rw [← he,← hf] at h
  by_contra hn
  have hj := su2_mul hg (su2_dagger hh)
  obtain ⟨U,hu,hU,hne⟩ := weyl_turn hj hn
  obtain ⟨Z,hZ⟩ := choose_endpoint hq hg hh hu
  have hc : H * link q Z * Gᴴ = U := by
    have hx : (G * Hᴴ)ᴴ * U * (G * Hᴴ)ᴴ = U := by
      rw [Matrix.mul_assoc,← hU,cancel_dagger (adjoint_unitary hj)]
    rw [← hx,← hZ,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc,cancel_dagger (adjoint_unitary hg),cancel_dagger (adjoint_unitary hh)]
  have he' := h 0 Z 0 Z (Commute.zero_left _) (Commute.zero_left _) (Commute.refl _) (Commute.zero_left _)
  apply small_crossing hu hj hne hn (q := q)
  simpa only [sub_self,sub_zero,hZ,hc,link_zero,Matrix.mul_one,conjTranspose_mul,
    conjTranspose_conjTranspose] using he'

end SeedCore.V5.BchA

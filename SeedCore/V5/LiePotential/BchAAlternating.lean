import SeedCore.V5.LiePotential.BchADiagonal

/-!
# Dwie ramy ustawione naprzemiennie

Po zrównaniu obu przekątnych pozostaje układ G,H,H,G. Macierz Weyla
odwraca niecentralny skok J = GH†. Podniesienie gradientu na jednej
osi prowadziłoby wtedy do logarytmów z dwóch różnych centralizatorów.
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

variable {q : ℝ} {G H K L J U : Mat2}

theorem distinct_inverse (hj : IsSU2Mat J) (hn : ¬ IsSign J) : J ≠ Jᴴ := by
  obtain ⟨u,hu,t,ht,rfl⟩ := noncentral_hopf hj (fun e => hn (.inl e)) (fun e => hn (.inr e))
  intro e
  rw [hopf_adj hu] at e
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod hu _ _).mp e
  have he : t = (k : ℝ) * Real.pi := by linarith
  exact ht (by rw [he,Real.sin_int_mul_pi])

theorem weyl_turn (hj : IsSU2Mat J) (hn : ¬ IsSign J) :
    ∃ U, IsSU2Mat U ∧ J * U = U * Jᴴ ∧ ¬ Commute U J := by
  let T := frame (0,1)
  have ht : IsSU2Mat T := frame_su2 (by simp [normSq] : normSq (0,1) = 1)
  have flip (z : ℂ) : diag₂ z (star z) * T = T * diag₂ (star z) z := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp [T,frame,SeedCore.L0_SU2Characterization.U,diag₂,Matrix.mul_apply,Fin.sum_univ_two]
  obtain ⟨u,hu,t,he⟩ := su2_hopf hj
  let U := frame u * T * (frame u)ᴴ
  have hU : IsSU2Mat U := su2_mul (su2_mul (frame_su2 hu) ht) (su2_dagger (frame_su2 hu))
  have hs : J * U = U * Jᴴ := by
    unfold U
    rw [he,hopf_adj hu,hopf_conjugate hu,hopf_conjugate hu,phase_neg,star_star,
      frame_conjugate_mul hu,frame_conjugate_mul hu,flip]
  refine ⟨U,hU,hs,?_⟩
  intro hc
  have e := congrArg (fun M => Uᴴ * M) (hc.eq.trans hs)
  apply distinct_inverse hj hn
  simpa only [← Matrix.mul_assoc,hU.1,Matrix.one_mul] using e

theorem crossing_forbidden (hu : IsSU2Mat U) (hne : ¬ Commute U J)
    (hj : IsSU2Mat J) (hn : ¬ IsSign J) {A B C D : Color}
    (h : A + B = C + D) (ha : link q A = U) (hb : link q B = Jᴴ)
    (hc : link q C = U) (hd : link q D = J) : False := by
  have hA := self_commutes_link q A
  have hB := self_commutes_link q B
  have hC := self_commutes_link q C
  have hD := self_commutes_link q D
  rw [ha] at hA
  rw [hb] at hB
  rw [hc] at hC
  rw [hd] at hD
  have hB' : Commute B.val J := by
    have e := congrArg Matrix.conjTranspose hB.eq.symm
    change B.val * J = J * B.val
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,herm] using e
  have he : A-C = D-B := by rw [eq_sub_iff_add_eq,sub_add_eq_add_sub,h,add_sub_cancel_left]
  have hz : A-C = 0 := by
    apply common_zero hu hne
    · exact hA.sub_left hC
    · rw [he]
      exact hD.sub_left hB'
  have hBD : D = B := sub_eq_zero.mp (he.symm.trans hz)
  exact distinct_inverse hj hn (hd.symm.trans ((congrArg (link q) hBD).trans hb))

theorem alternating_sign (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (h : ClosedSquare q G H H G) : IsSign (G * Hᴴ) := by
  by_contra hn
  have hj := su2_mul hg (su2_dagger hh)
  obtain ⟨U,hu,he,hne⟩ := weyl_turn hj hn
  obtain ⟨T,ht⟩ := choose_endpoint hq hg hh hu
  have hc : H * link q T * Gᴴ = U := by
    have hx : (G * Hᴴ)ᴴ * U * (G * Hᴴ)ᴴ = U := by
      rw [Matrix.mul_assoc,← he,cancel_dagger (adjoint_unitary hj)]
    rw [← hx,← ht,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc,cancel_dagger (adjoint_unitary hg),cancel_dagger (adjoint_unitary hh)]
  obtain ⟨A,B,C,D,hp,hA,hB,hC,hD⟩ := h 0 T 0 T (Commute.zero_left _) (Commute.zero_left _)
    (Commute.refl _) (Commute.zero_left _)
  simp only [sub_self,sub_zero,ht,hc,link_zero,Matrix.mul_one] at hA hB hC hD
  have hB' : link q B = (G * Hᴴ)ᴴ := by
    rw [hB,conjTranspose_mul,conjTranspose_conjTranspose]
  exact crossing_forbidden hu hne hj hn hp hA hB' hC hD

theorem square_edge_sign (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hk : IsSU2Mat K) (hl : IsSU2Mat L) (h : ClosedSquare q G H K L) :
    IsSign (G * Hᴴ) := by
  have he := square_diagonal hq hg hh hk hl h
  have hf := square_diagonal hq hh hg hl hk (flip_horizontal h)
  rw [← he,← hf] at h
  exact alternating_sign hq hg hh h

end SeedCore.V5.BchA

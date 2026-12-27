import SeedCore.V5.LiePotential.BchAMirror
import SeedCore.V5.LiePotential.BchASignBound
import SeedCore.V5.LiePotential.BchATiles
import SeedCore.V5.LiePotential.BchACentral

/-!
# Zmiana znaku na jednej z krawędzi czystego cechowania

Odbicie daje rzeczywisty gradient, który jest równocześnie czystym
cechowaniem po projekcji. Mimo tej podwójnej płaskości żaden wybór
gałęzi nie zachowuje zerowego kosztu po zmianie znaku pierwszego łącza.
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

namespace Mirror

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3} {g : Gauge n}

def labels (q : ℝ) (a b : Fin 3) (x : Sites n) : Sites n → Color :=
  paint a b x 0 (mark q 50 X) (mark q 25 D) (mark q 50 X + mark q 25 Y)

theorem pure_projection (hq : q ≠ 0) (hab : a ≠ b) (x : Sites n) :
    ∃ k : Gauge n, Lifts q k 0 (gradient (labels q a b x)) :=
  two_paths_image hab x (sums q) (products hq)

theorem edges (q : ℝ) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) (x : Sites n) :
    let A := gradient (labels q a b x)
    A a x = mark q 50 X ∧ A b (after a x) = mark q 25 Y ∧
    A a (after b x) = mark q 50 C ∧ A b x = mark q 25 D := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := paint_values hab ha hb x 0
    (mark q 50 X) (mark q 25 D) (mark q 50 X + mark q 25 Y)
  simp only [gradient,labels,SeedCore.L3_LatticeHodge.after_comm a b x,e₁,e₂,e₃,e₄,
    sub_zero,add_sub_cancel_left,true_and,and_true]
  rw [sums,add_sub_cancel_right]

theorem signed_curl_bound (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    {x : Sites n} {B : Potential n}
    (hne : link q (B a x) = -link q (gradient (labels q a b x) a x))
    (hl : ∀ i y, link q (B i y) = link q (gradient (labels q a b x) i y) ∨
      link q (B i y) = -link q (gradient (labels q a b x) i y)) :
    Real.pi^2 / 9 ≤ q^2 * lengthSq (curl B a b x) := by
  let A := gradient (labels q a b x)
  have hA : energy A = 0 := gradient_zero _
  have h : curl B a b x = curl (B-A) a b x := by
    rw [curl_sub,(energy_zero_iff _).mp hA,sub_zero]
  rw [h,curl]
  obtain ⟨e₁,e₂,e₃,e₄⟩ := edges q hab ha hb x
  have h₂ := hl b (after a x)
  have h₃ := hl a (after b x)
  have h₄ := hl b x
  simp only [A,Pi.sub_apply,e₁,e₂,e₃,e₄] at hne h₂ h₃ h₄ ⊢
  obtain ⟨k,hk⟩ := minus_shift X_spec.1 hq (by norm_num : (0 : ℝ) < 50) (by norm_num) hne
  obtain ⟨l,hl'⟩ := signed_shift Y_spec.1 hq (by norm_num : (0 : ℝ) < 25) (by norm_num) h₂
  obtain ⟨m,hm⟩ := signed_shift C_spec.1 hq (by norm_num : (0 : ℝ) < 50) (by norm_num) h₃
  obtain ⟨p,hp⟩ := signed_shift D_spec.1 hq (by norm_num : (0 : ℝ) < 25) (by norm_num) h₄
  rw [hk,hl',hm,hp]
  exact parity_bound hq k l m p

theorem signed_flat_bound (hq : q ≠ 0) (hc : CentralJumps g)
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) {x : Sites n} (hn : jump g a x = -1)
    {B : Potential n} (hl : Lifts q g (gradient (labels q a b x)) B) :
    Real.pi^2 / 18 ≤ q^2 * energy B := by
  have h₁ := removeFrame_link hc hl a x
  rw [hn,Matrix.mul_neg,Matrix.mul_one] at h₁
  have h := signed_curl_bound hq hab ha hb h₁ (fun i y => by
    have e := removeFrame_link hc hl i y
    rcases hc i y with he | he
    · exact Or.inl (by rw [e,he,Matrix.mul_one])
    · exact Or.inr (by rw [e,he,Matrix.mul_neg,Matrix.mul_one]))
  have hi : lengthSq (curl (removeFrame g B) a b x) = lengthSq (curl B a b x) := by
    rw [removeFrame_curl]
    exact trPair_conjugate (isUnitaryMat_conjTranspose (g.unitary 0)) _ _
  rw [hi] at h
  have le := h.trans (mul_le_mul_of_nonneg_left (face_le_energy B hab x) (sq_nonneg q))
  linarith

theorem signed_flat_gap (hq : q ≠ 0) (hc : CentralJumps g)
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) {x : Sites n} (hn : jump g a x = -1)
    {B : Potential n} (hl : Lifts q g (gradient (labels q a b x)) B) : 0 < energy B := by
  have h := signed_flat_bound hq hc hab ha hb hn hl
  have hp : 0 < q^2 * energy B := lt_of_lt_of_le (by positivity) h
  exact pos_of_mul_pos_right hp (sq_nonneg q)

end Mirror

end SeedCore.V5.BchA

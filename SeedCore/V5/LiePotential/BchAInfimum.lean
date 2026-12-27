import SeedCore.V5.LiePotential.BchAApprox
import SeedCore.V5.LiePotential.BchAFlat

/-!
# Infimum w całym włóknie

Sama niemożność trafienia w koszt zero nie wykluczała jeszcze ciągu
coraz większych logarytmów z energią dążącą do zera. Dowodzimy, że dla
każdego niestałego g istnieje czysty gradient, na którym także taki ciąg
jest niemożliwy. Nie zakładamy osiągania infimum.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {a b : Fin 3} {g : Gauge n}

def NearFlat (q : ℝ) (g : Gauge n) : Prop :=
  ∀ f : Sites n → Color, (∃ k : Gauge n, Lifts q k 0 (gradient f)) →
    ∀ d : ℝ, 0 < d → ∃ B, Lifts q g (gradient f) B ∧ q^2 * energy B < d

theorem approx_of_near (hg : NearFlat q g) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (x : Sites n) : ApproxSquare q (g.val x) (g.val (after a x)) (g.val (after b x))
      (g.val (after b (after a x))) := by
  intro P Q R S hpq hpr hqs hrs d hd
  let f := paint a b x P Q R S
  obtain ⟨B,hB,hlt⟩ := hg f (paint_pure q hab x hpq hpr hqs hrs) (d/2) (by positivity)
  have he (i : Fin 3) (y : Sites n) :
      link q (B i y) = g.val y * link q (f (after i y) - f y) * (g.val (after i y))ᴴ :=
    congrFun (congrFun hB i) y
  obtain ⟨e₁,e₂,e₃,e₄⟩ := paint_values hab ha hb x P Q R S
  have h₁ := he a x
  have h₂ := he b (after a x)
  have h₃ := he a (after b x)
  have h₄ := he b x
  rw [SeedCore.L3_LatticeHodge.after_comm a b x] at h₃
  simp only [f,e₁,e₂,e₃,e₄] at h₁ h₂ h₃ h₄
  have hl := mul_le_mul_of_nonneg_left (face_le_energy B hab x) (sq_nonneg q)
  have hh : q^2 * lengthSq (curl B a b x) < d := by linarith
  exact ⟨B a x,B b (after a x),B a (after b x),B b x,hh,h₁,h₂,h₃,h₄⟩

theorem near_central (hq : q ≠ 0) (hg : NearFlat q g)
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) : CentralJumps g := by
  intro i x
  by_cases hi : n i = 1
  · exact Or.inl (by rw [jump,collapsed hi,(g.unitary x).2])
  have hi' : 1 < n i := by have := NeZero.ne (n i); omega
  have ht : ∃ j, i ≠ j ∧ 1 < n j := by
    by_cases h : i = a
    · subst i
      exact ⟨b,hab,hb⟩
    exact ⟨a,h,ha⟩
  obtain ⟨j,hj,hj'⟩ := ht
  have h := approx_of_near hg hj hi' hj' x
  exact approx_edge_sign hq (g.property _) (g.property _) (g.property _) (g.property _) h

theorem near_rigid (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hg : NearFlat q g) : ∀ x, g.val x = g.val 0 := by
  have hc := near_central hq hg hab ha hb
  apply constant_of_edges
  intro i x
  by_cases hi : n i = 1
  · rw [collapsed hi]
  have hi' : 1 < n i := by have := NeZero.ne (n i); omega
  rcases hc i x with h₁ | h₁
  · have he := jump_cancel g i x
    rw [h₁,Matrix.one_mul] at he
    exact he.symm
  have ht : ∃ j, i ≠ j ∧ 1 < n j := by
    by_cases h : i = a
    · subst i
      exact ⟨b,hab,hb⟩
    exact ⟨a,h,ha⟩
  obtain ⟨j,hj,hj'⟩ := ht
  obtain ⟨B,hB,he⟩ := hg (Mirror.labels q i j x) (Mirror.pure_projection hq hj x)
    (Real.pi^2/18) (by positivity)
  exact (he.not_ge (Mirror.signed_flat_bound hq hc hj hi' hj' h₁ hB)).elim

theorem infimum_gap (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (hn : ¬ ∀ x, g.val x = g.val 0) :
    ∃ (f : Sites n → Color) (k : Gauge n) (d : ℝ), 0 < d ∧ Lifts q k 0 (gradient f) ∧
      ∀ B, Lifts q g (gradient f) B → d ≤ q^2 * energy B := by
  have h : ¬ NearFlat q g := fun hg => hn (near_rigid hq hab ha hb hg)
  unfold NearFlat at h
  push Not at h
  obtain ⟨f,⟨k,hk⟩,d,hd,hf⟩ := h
  exact ⟨f,k,d,hd,hk,hf⟩

end SeedCore.V5.BchA

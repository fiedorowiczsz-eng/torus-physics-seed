import SeedCore.V5.LiePotential.BchAConnectivity
import SeedCore.V5.LiePotential.BchADiscrete
import SeedCore.V5.LiePotential.BchAFlip

/-!
# Redukcja skoków centralnych do znaków

Jeżeli różnice sąsiednich ram należą do centrum, działanie dołączone
jest takie samo w każdym węźle. Zdejmujemy je jedną stałą zmianą ramy.
Na rzutach potencjałów pozostają tylko znaki przypisane krawędziom.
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

theorem jump_cancel (g : Gauge n) (i : Fin 3) (x : Sites n) :
    jump g i x * g.val (after i x) = g.val x := by
  rw [jump, Matrix.mul_assoc, (g.unitary _).1, Matrix.mul_one]

theorem constant_ad (hc : CentralJumps g) (M : Mat2) (x : Sites n) :
    g.val x * M * (g.val x)ᴴ = g.val 0 * M * (g.val 0)ᴴ := by
  apply constant_of_edges (fun y => g.val y * M * (g.val y)ᴴ) _ x
  intro i y
  have he := jump_cancel g i y
  rcases hc i y with h | h <;> rw [h] at he <;>
    rw [← he] <;> simp

theorem central_product (hc : CentralJumps g) (M : Mat2) (i : Fin 3) (x : Sites n) :
    g.val x * M * (g.val (after i x))ᴴ = g.val 0 * M * (g.val 0)ᴴ * jump g i x := by
  rw [← constant_ad hc M x, jump, Matrix.mul_assoc (g.val x * M),
    cancel_dagger (g.unitary x)]

def removeFrame (g : Gauge n) (B : Potential n) : Potential n :=
  fun i x => adjMap (isUnitaryMat_conjTranspose (g.unitary 0)) (B i x)

theorem removeFrame_curl (g : Gauge n) (B : Potential n) (i j : Fin 3) (x : Sites n) :
    curl (removeFrame g B) i j x =
      adjMap (isUnitaryMat_conjTranspose (g.unitary 0)) (curl B i j x) := by
  simp only [removeFrame, curl, map_sub, map_add]

theorem removeFrame_link {A B : Potential n} (hc : CentralJumps g) (hl : Lifts q g A B)
    (i : Fin 3) (x : Sites n) :
    link q (removeFrame g B i x) = link q (A i x) * jump g i x := by
  have he : link q (B i x) = g.val x * link q (A i x) * (g.val (after i x))ᴴ :=
    congrFun (congrFun hl i) x
  change link q (adj (isUnitaryMat_conjTranspose (g.unitary 0)) (B i x)) = _
  rw [link_conjugate, conjTranspose_conjTranspose, he, central_product hc]
  rcases hc i x with h | h <;>
    simp only [h, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_assoc, (g.unitary 0).1, cancel_dagger (g.unitary 0)]

/-- Nawet nieciągły wybór gałęzi nie usuwa skutku zmiany znaku na ścianie.
Kontrprzykład ma zerową energię przed zmianą. -/
theorem central_flip_gap (hq : q ≠ 0) (hc : CentralJumps g)
    (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b) {x : Sites n} (hn : jump g a x = -1)
    {B : Potential n} (hl : Lifts q g (signTest q a b x) B) : 0 < energy B := by
  apply energy_pos_of_curl (a := a) (b := b) (x := x)
  intro h
  have h₁ := removeFrame_link hc hl a x
  rw [hn,Matrix.mul_neg,Matrix.mul_one] at h₁
  apply signed_curl_gap hq hab ha hb h₁
  · intro i y
    have e := removeFrame_link hc hl i y
    rcases hc i y with he | he
    · exact Or.inl (by rw [e,he,Matrix.mul_one])
    · exact Or.inr (by rw [e,he,Matrix.mul_neg,Matrix.mul_one])
  · rw [removeFrame_curl,h,map_zero]

theorem preserves_two_axes (hq : q ≠ 0) (hab : a ≠ b) (ha : 1 < n a) (hb : 1 < n b)
    (g : Gauge n) : Preserves q g ↔ ∀ x, g.val x = g.val 0 := by
  refine ⟨fun hg => ?_, fun h => global_lift q g h⟩
  have ht (i : Fin 3) : ∃ j, j ≠ i ∧ 1 < n j := by
    by_cases h : a = i
    · exact ⟨b, h ▸ Ne.symm hab, hb⟩
    exact ⟨a,h,ha⟩
  have hc : CentralJumps g := by
    intro i x
    obtain ⟨j,hj,h⟩ := ht i
    exact preserves_jump hq hg hj h x
  apply constant_of_edges
  intro i x
  by_cases h : n i = 1
  · rw [collapsed h]
  have hi : 1 < n i := by have := NeZero.ne (n i); omega
  rcases hc i x with h₁ | h₁
  · have he := jump_cancel g i x
    rw [h₁,Matrix.one_mul] at he
    exact he.symm
  obtain ⟨j,hj,h⟩ := ht i
  obtain ⟨B,hB,he⟩ := hg (signTest q i j x)
  exact ((central_flip_gap hq hc (Ne.symm hj) hi h h₁ hB).ne'
    (he.trans (gradient_zero _))).elim

end SeedCore.V5.BchA

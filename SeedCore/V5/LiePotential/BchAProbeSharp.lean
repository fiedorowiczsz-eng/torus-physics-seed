import SeedCore.V5.LiePotential.BchAProbeBounds
import SeedCore.V5.LiePotential.BchALocal

/-!
# Osiągalność granicy dla skoków centralnych

Dla skoków ±I wystarczają gradienty wysokości 0 i π/q. Na każdym
ujemnym łączu oba pola osiągają dolną granicę przesunięcia.
Każdy inny skok wymaga ściśle większego przesunięcia jednego z pól.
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

namespace Displacement

open Mirror (X Y X_spec Y_spec)
open SeedCore.V5.B1Restrict (axis_self)
variable {u v w : SeedPair} {q : ℝ}

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {g : Gauge n}
  {A B : Potential n} {i : Fin 3} {x : Sites n}

theorem signs (hc : CentralJumps g) (x : Sites n) :
    g.val x = g.val 0 ∨ g.val x = -g.val 0 := by
  let ok (y : Sites n) := g.val y = g.val 0 ∨ g.val y = -g.val 0
  have he (i : Fin 3) (y : Sites n) : ok y = ok (after i y) := by
    have hh := jump_cancel g i y
    rcases hc i y with h | h
    · rw [h,Matrix.one_mul] at hh
      simp only [ok,hh]
    rw [h,Matrix.neg_mul,Matrix.one_mul] at hh
    unfold ok
    rw [← hh,neg_eq_iff_eq_neg,neg_inj]
    exact propext or_comm
  change ok x
  rw [constant_of_edges ok he x]
  exact Or.inl rfl

open Classical in
def height (g : Gauge n) (q : ℝ) (x : Sites n) : ℝ :=
  if g.val x = g.val 0 then 0 else Real.pi / q

theorem height_difference (hc : CentralJumps g) (q : ℝ) (i : Fin 3) (x : Sites n) :
    (jump g i x = 1 ∧ height g q (after i x) - height g q x = 0) ∨
    (jump g i x = -1 ∧ |height g q (after i x) - height g q x| = |Real.pi / q|) := by
  have hh := jump_cancel g i x
  rcases hc i x with h | h
  · rw [h,Matrix.one_mul] at hh
    exact Or.inl ⟨h,by simp [height,hh]⟩
  rw [h,Matrix.neg_mul,Matrix.one_mul] at hh
  have hz : -g.val 0 ≠ g.val 0 := by
    intro he
    have hm := congrArg (fun M => M * (g.val 0)ᴴ) he
    rw [Matrix.neg_mul,(g.unitary 0).2] at hm
    exact one_ne_minus hm.symm
  right
  refine ⟨h,?_⟩
  unfold height
  rw [← hh]
  rcases signs hc (after i x) with he | he <;> simp [he,hz]

def adjusted (g : Gauge n) (q : ℝ) (u : SeedPair) : Potential n :=
  gradient fun y => ((code y : ℝ) * (2 * Real.pi) / q) • fromSeed u + height g q y • fromSeed u

theorem adjusted_at (g : Gauge n) (q : ℝ) (u : SeedPair) (i : Fin 3) (x : Sites n) :
    adjusted g q u i x =
      probe n q u i x + (height g q (after i x) - height g q x) • fromSeed u := by
  simp only [adjusted,probe,gradient,color_sub_smul]
  abel

theorem adjusted_lifts (hu : normSq u = 1) (hq : q ≠ 0) (hc : CentralJumps g) :
    Lifts q g (probe n q u) (adjusted g q u) := by
  funext i x
  let t := height g q (after i x) - height g q x
  have hl : link q (t • fromSeed u) = jump g i x := by
    rcases height_difference hc q i x with ⟨hj,ht⟩ | ⟨hj,ht⟩
    · rw [hj,show t = 0 from ht,zero_smul,link_zero]
    exact (half_rotation hu hq ht).trans hj.symm
  have he : Commute (probe n q u i x).val (t • fromSeed u).val := by
    rw [probe_at,Submodule.coe_smul,Submodule.coe_smul]
    exact ((Commute.refl _).smul_left _).smul_right _
  change link q (adjusted g q u i x) = g.val x * link q (probe n q u i x) * (g.val (after i x))ᴴ
  rw [adjusted_at,link_add q he,probe_link hu hq,Matrix.one_mul,Matrix.mul_one]
  exact hl

theorem adjusted_bound (hu : normSq u = 1) (hq : q ≠ 0) (hc : CentralJumps g)
    (i : Fin 3) (x : Sites n) :
    shiftSq q u (adjusted g q u) i x ≤ Real.pi^2 := by
  rw [shiftSq,adjusted_at,add_sub_cancel_left,lengthSq,axial_length hu]
  rcases height_difference hc q i x with ⟨_,ht⟩ | ⟨_,ht⟩
  · rw [ht]
    simp [sq_nonneg]
  rw [← sq_abs (height g q (after i x) - height g q x),ht,sq_abs,← mul_pow,mul_div_cancel₀ _ hq]

theorem adjusted_eq (hu : normSq u = 1) (hq : q ≠ 0) (hc : CentralJumps g)
    (hj : jump g i x = -1) :
    shiftSq q u (adjusted g q u) i x = Real.pi^2 :=
  le_antisymm (adjusted_bound hu hq hc i x)
    (negative hu hq hj (adjusted_lifts hu hq hc))

theorem closed_iff (hq : q ≠ 0) (g : Gauge n) :
    (∃ A B, Lifts q g (probe n q X) A ∧ Lifts q g (probe n q Y) B ∧
      energy A = 0 ∧ energy B = 0 ∧
      ∀ i x, shiftSq q X A i x ≤ Real.pi^2 ∧ shiftSq q Y B i x ≤ Real.pi^2) ↔
        CentralJumps g := by
  constructor
  · rintro ⟨A,B,hA,hB,_,_,he⟩ i x
    by_contra! h
    have hn : g.val x ≠ g.val (after i x) := by
      intro hx
      exact h.1 (by rw [jump,hx,(g.unitary _).2])
    have hh := noncentral hq hn h.2 hA hB
    linarith [(he i x).1,(he i x).2,sq_pos_of_pos Real.pi_pos]
  · intro hc
    exact ⟨_,_,adjusted_lifts X_spec.1 hq hc,adjusted_lifts Y_spec.1 hq hc,
      gradient_zero _,gradient_zero _,
      fun i x => ⟨adjusted_bound X_spec.1 hq hc i x,adjusted_bound Y_spec.1 hq hc i x⟩⟩

end Displacement

end SeedCore.V5.BchA

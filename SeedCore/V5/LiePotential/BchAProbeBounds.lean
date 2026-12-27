import SeedCore.V5.LiePotential.BchAProbes
import SeedCore.V5.LiePotential.BchACentral

/-!
# Jednostajna przeszkoda dla małych przesunięć

Te same dwa rzeczywiste gradienty wykrywają każdą niestałą zmianę
ramy na każdej kracie. W każdym miejscu o różnych ramach końcowych
przynajmniej jeden z tych gradientów trzeba przesunąć o π/|q|
lub więcej w metryce trPair. Nie zakładamy zachowania energii.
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

def shiftSq (q : ℝ) (u : SeedPair) (A : Potential n) (i : Fin 3) (x : Sites n) : ℝ :=
  q^2 * lengthSq (A i x - probe n q u i x)

theorem target (hu : normSq u = 1) (hq : q ≠ 0) (h : Lifts q g (probe n q u) A)
    (i : Fin 3) (x : Sites n) : link q (A i x) = jump g i x := by
  simpa only [project,nonAbelianGaugeTransform,probe_link hu hq,Matrix.mul_one,jump]
    using congrFun (congrFun h i) x

theorem jump_ne (h : g.val x ≠ g.val (after i x)) : jump g i x ≠ 1 := by
  intro he
  have ht := jump_cancel g i x
  rw [he,Matrix.one_mul] at ht
  exact h ht.symm

theorem noncentral (hq : q ≠ 0) (hx : g.val x ≠ g.val (after i x))
    (hn : jump g i x ≠ -1) (hA : Lifts q g (probe n q X) A)
    (hB : Lifts q g (probe n q Y) B) :
    4 * Real.pi^2 ≤ shiftSq q X A i x + shiftSq q Y B i x := by
  have h := joint_projection (target X_spec.1 hq hA i x) (target Y_spec.1 hq hB i x)
    (jump_ne hx) hn (radius q i x)
  have he := mul_le_mul_of_nonneg_left h (sq_nonneg q)
  rw [radius_sq hq] at he
  have hs : x ≠ after i x := fun e => hx (congrArg g.val e)
  rw [shiftSq,shiftSq,probe_at,probe_at,← mul_add]
  exact le_trans (le_mul_of_one_le_left (by positivity) (int_square (step_ne hs))) he

theorem negative (hu : normSq u = 1) (hq : q ≠ 0) (hj : jump g i x = -1)
    (hA : Lifts q g (probe n q u) A) :
    Real.pi^2 ≤ shiftSq q u A i x :=
  opposite_centres ((target hu hq hA i x).trans hj) (probe_link hu hq i x)

/-- Jeśli skok jest niecentralny, można podwoić stałą po lewej stronie. -/
theorem edge (hq : q ≠ 0) (hx : g.val x ≠ g.val (after i x))
    (hA : Lifts q g (probe n q X) A) (hB : Lifts q g (probe n q Y) B) :
    Real.pi^2 ≤ shiftSq q X A i x ∨ Real.pi^2 ≤ shiftSq q Y B i x := by
  by_cases hn : jump g i x = -1
  · exact Or.inl (negative X_spec.1 hq hn hA)
  have he := noncentral hq hx hn hA hB
  by_contra! h
  linarith [sq_nonneg Real.pi]

theorem pair_gap (hq : q ≠ 0) (hg : ¬ ∀ y, g.val y = g.val 0)
    (hA : Lifts q g (probe n q X) A) (hB : Lifts q g (probe n q Y) B) :
    ∃ i x, Real.pi^2 ≤ shiftSq q X A i x ∨ Real.pi^2 ≤ shiftSq q Y B i x := by
  by_contra h
  apply hg
  apply constant_of_edges
  intro i x
  by_contra hx
  exact h ⟨i,x,edge hq hx hA hB⟩

theorem small_iff (hq : q ≠ 0) (g : Gauge n) :
    (∃ A B, Lifts q g (probe n q X) A ∧ Lifts q g (probe n q Y) B ∧
      ∀ i x, shiftSq q X A i x < Real.pi^2 ∧ shiftSq q Y B i x < Real.pi^2) ↔
        ∀ x, g.val x = g.val 0 := by
  constructor
  · rintro ⟨A,B,hA,hB,he⟩
    by_contra hg
    obtain ⟨i,x,hs⟩ := pair_gap hq hg hA hB
    exact hs.elim (he i x).1.not_ge (he i x).2.not_ge
  · intro hg
    have same {u : SeedPair} (hu : normSq u = 1) : Lifts q g (probe n q u) (probe n q u) := by
      funext i x
      simp only [project,probe_link hu hq,nonAbelianGaugeTransform,Matrix.mul_one,hg,(g.unitary 0).2]
    refine ⟨_,_,same X_spec.1,same Y_spec.1,fun i x => ?_⟩
    simp [shiftSq,lengthSq,trPair,sq_pos_of_pos Real.pi_pos]

end Displacement

end SeedCore.V5.BchA

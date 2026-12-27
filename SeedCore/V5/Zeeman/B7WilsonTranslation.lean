import SeedCore.V5.Zeeman.B7WilsonOperator
import SeedCore.L3_LatticeHodge

/-!
# B7.2. Symetrie przesunięć i rozkład na dwa znaki

Warunek na łączach jest sprawdzany wprost w badanym tle.
Inwolucyjność jest potrzebna wyłącznie na rozkładanym wektorze.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B7Wilson

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open scoped BigOperators Topology

open SeedCore.L3_LatticeHodge

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def translate (a : Fin 3) (Ψ : DiracField n) : DiracField n :=
  fun x => Ψ (after a x)

def Symmetry (a : Fin 3) (A : LinkArray n) : Prop :=
  ∀ b x, A b (after a x) = A b x

def Parity (a : Fin 3) (e : ℂ) (Ψ : DiracField n) : Prop :=
  translate a Ψ = e • Ψ

theorem translate_comm (a b : Fin 3) (Ψ : DiracField n) :
    translate a (translate b Ψ) = translate b (translate a Ψ) := by
  funext x
  simp only [translate, after_comm a b]

theorem translate_add (a : Fin 3) (U V : DiracField n) :
    translate a (U + V) = translate a U + translate a V := rfl

theorem translate_smul (a : Fin 3) (c : ℂ) (U : DiracField n) :
    translate a (c • U) = c • translate a U := rfl

theorem translate_operator {a : Fin 3} {A : LinkArray n} (ha : Symmetry a A)
    (m r q : ℝ) (Ψ : DiracField n) :
    diracWilsonH m r q A (translate a Ψ) = translate a (diracWilsonH m r q A Ψ) := by
  have hg (b : Fin 3) (x : Sites n) : gridLink q A b (after a x) = gridLink q A b x := by
    rw [gridLink, ha b x]
    rfl
  have hk (s : ℝ) (u : WeylField n) (x : Sites n) :
      weylKin s q A (fun y => u (after a y)) x = weylKin s q A u (after a x) := by
    unfold weylKin
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [covDiff, ← after_before_comm a b, after_comm b a, hg]
  have hw (u : WeylField n) (x : Sites n) :
      massWilsonOp m r q A (fun y => u (after a y)) x = massWilsonOp m r q A u (after a x) := by
    suffices h : wilsonLap q A (fun y => u (after a y)) x = wilsonLap q A u (after a x) by
      rw [massWilsonOp, h, massWilsonOp]
    unfold wilsonLap
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← after_before_comm a b, after_comm b a, hg]
  funext x
  exact Prod.ext (congrArg₂ (· + ·) (hk 1 (left Ψ) x) (hw (right Ψ) x))
    (congrArg₂ (· + ·) (hk (-1) (right Ψ) x) (hw (left Ψ) x))

theorem Eigen.translate_of {a : Fin 3} {m r q E : ℝ} {A : LinkArray n} {Ψ : DiracField n}
    (he : Eigen m r q A E Ψ) (ha : Symmetry a A) :
    Eigen m r q A E (translate a Ψ) := by
  unfold Eigen at *
  rw [translate_operator ha, he, translate_smul]

theorem Parity.apply {a : Fin 3} {e : ℂ} {Ψ : DiracField n} (h : Parity a e Ψ) (x : Sites n) :
    Ψ (after a x) = e • Ψ x := congrFun h x

theorem Parity.backward {a : Fin 3} {e : ℂ} {Ψ : DiracField n} (h : Parity a e Ψ)
    (he : e * e = 1) (x : Sites n) : Ψ (before a x) = e • Ψ x := by
  have hf := h.apply (before a x)
  rw [after_before] at hf
  conv => rhs; rw [hf, smul_smul, he, one_smul]

theorem parity_plus {a : Fin 3} {Ψ : DiracField n} (h : translate a (translate a Ψ) = Ψ) :
    Parity a 1 (Ψ + translate a Ψ) := by
  rw [Parity, translate_add, h, one_smul, add_comm]

theorem parity_minus {a : Fin 3} {Ψ : DiracField n} (h : translate a (translate a Ψ) = Ψ) :
    Parity a (-1) (Ψ - translate a Ψ) := by
  change translate a Ψ - translate a (translate a Ψ) = (-1 : ℂ) • (Ψ - translate a Ψ)
  rw [h, neg_one_smul, neg_sub]

theorem Parity.plus {b : Fin 3} {e : ℂ} {Ψ : DiracField n} (h : Parity b e Ψ) (a : Fin 3) :
    Parity b e (Ψ + translate a Ψ) := by
  unfold Parity at *
  rw [translate_add, translate_comm b a, h, translate_smul, smul_add]

theorem Parity.minus {b : Fin 3} {e : ℂ} {Ψ : DiracField n} (h : Parity b e Ψ) (a : Fin 3) :
    Parity b e (Ψ - translate a Ψ) := by
  change translate b Ψ - translate b (translate a Ψ) = e • (Ψ - translate a Ψ)
  unfold Parity at h
  rw [translate_comm b a, h, translate_smul, smul_sub]

omit [∀ a, NeZero (n a)] in
theorem recover_span {U V Φ : DiracField n}
    (hp : ∃ c : ℂ, U + V = c • Φ) (hm : ∃ c : ℂ, U - V = c • Φ) :
    ∃ c : ℂ, U = c • Φ := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨m,hm⟩ := hm
  refine ⟨(p + m) / 2, ?_⟩
  apply smul_right_injective (DiracField n) (show (2 : ℂ) ≠ 0 by norm_num)
  change (2 : ℂ) • U = (2 : ℂ) • (((p + m) / 2) • Φ)
  rw [smul_smul, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), add_smul, ← hp, ← hm,
    two_smul]
  abel

end SeedCore.V5.B7Wilson

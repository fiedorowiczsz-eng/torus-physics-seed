import SeedCore.V5.Zeeman.B7WilsonAlternation
import SeedCore.V5.Zeeman.B7WilsonCorners

/-!
# B7.2. Pełne kryterium istnienia chiralnego stanu własnego przy A = 0

Dopuszczalne znaki −1 występują tylko na parzystych osiach. Każdy
dopuszczalny układ znaków jest realizowany przez jawne pole. Kryterium
nie wyklucza superpozycji w tej samej przestrzeni własnej.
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

variable {n : Fin 3 → ℕ}

def Allowed (n : Fin 3 → ℕ) (u : Fin 3 → ℝ) : Prop :=
  (∀ a, u a = 1 ∨ u a = -1) ∧ ∀ a, u a = -1 → Even (n a)

def stripe (u : Fin 3 → ℝ) (a : Fin 3) (x : Sites n) : ℝ :=
  if u a = 1 then 1 else alternating a x

def wave (u : Fin 3 → ℝ) (x : Sites n) : ℝ := ∏ a, stripe u a x

def plane (n : Fin 3 → ℕ) (s : ℝ) (u : Fin 3 → ℝ) : DiracField n :=
  pack s (fun x => ((wave u x : ℂ), 0))

theorem plane_chiral (n : Fin 3 → ℕ) {s : ℝ} (hs : s ^ 2 = 1) (u : Fin 3 → ℝ) :
    Chiral s (plane n s u) := chiral_pack hs _

variable [∀ a, NeZero (n a)] {m r q E s : ℝ} {u : Fin 3 → ℝ}

theorem stripe_shift (hu : Allowed n u) (a c : Fin 3) (x : Sites n) :
    stripe u a (after c x) = (if a = c then u a else 1) * stripe u a x := by
  rcases hu.1 a with hp | hp
  · simp [stripe, hp]
  · have h := alternating_shift (hu.2 a hp) c x
    by_cases hac : a = c
    · subst c
      norm_num [stripe, hp, h]
    · simp [stripe, hp, h, hac, Ne.symm hac]

theorem wave_shift (hu : Allowed n u) (c : Fin 3) (x : Sites n) :
    wave u (after c x) = u c * wave u x := by
  simp only [wave, stripe_shift hu, Finset.prod_mul_distrib]
  simp

theorem plane_corner (s : ℝ) (hu : Allowed n u) : Corner u (plane n s u) := by
  refine ⟨hu.1,fun a => ?_⟩
  funext x
  simp only [translate, plane, pack, wave_shift hu, Complex.ofReal_mul, Pi.smul_apply,
    Prod.smul_mk, smul_eq_mul, mul_zero]
  rw [mul_left_comm (s : ℂ)]

theorem plane_zero (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (s : ℝ) (u : Fin 3 → ℝ) :
    plane n s u 0 = ((1,0), ((s : ℂ),0)) := by
  have hw : wave u (0 : Sites n) = 1 := by simp [wave, stripe, alternating]
  simp [plane, pack, hw]

theorem plane_ne (s : ℝ) (u : Fin 3 → ℝ) : plane n s u ≠ 0 := by
  intro h
  have hz := congrArg (fun z : DiracSpinor => z.1.1) (congrFun h 0)
  rw [plane_zero] at hz
  exact one_ne_zero hz

theorem corner_eigen {Ψ : DiracField n} (hs : s ^ 2 = 1) (hc : Chiral s Ψ) (hp : Corner u Ψ)
    (hE : s*E = m + r*(3 - ∑ i, u i)) : Eigen m r q 0 E Ψ := by
  have hsquare (a : Fin 3) : (u a : ℂ) * u a = 1 := by
    rcases hp.1 a with h | h <;> simp [h]
  have ha (a : Fin 3) (x : Sites n) :
      left Ψ (after a x) = (u a : ℂ) • left Ψ x := congrArg Prod.fst ((hp.2 a).apply x)
  have hb (a : Fin 3) (x : Sites n) :
      left Ψ (before a x) = (u a : ℂ) • left Ψ x :=
    congrArg Prod.fst ((hp.2 a).backward (hsquare a) x)
  apply (free_chiral_eigen_iff m r q E hs hc).mpr
  refine ⟨fun a x => (ha a x).trans (hb a x).symm,?_⟩
  funext x
  have hw (a : Fin 3) :
      (2 : ℂ) • left Ψ x - star (gridLink q 0 a x) • left Ψ (after a x) -
        gridLink q 0 a (before a x) • left Ψ (before a x) =
        ((2 : ℂ) - 2*u a) • left Ψ x := by
    rw [gridLink_zero, gridLink_zero, star_one, one_smul, one_smul, ha, hb, sub_smul,
      mul_smul, two_smul, two_smul]
    abel
  rw [massWilsonOp, wilsonLap, Fin.sum_univ_three, hw, hw, hw, ← add_smul, ← add_smul,
    smul_smul, ← add_smul, Pi.smul_apply, hE, Fin.sum_univ_three]
  apply congrArg (fun z : ℂ => z • left Ψ x)
  push_cast
  ring

theorem plane_eigen (q : ℝ) (hs : s ^ 2 = 1) (hu : Allowed n u)
    (hE : s*E = m + r*(3 - ∑ i, u i)) : Eigen m r q 0 E (plane n s u) :=
  corner_eigen hs (plane_chiral _ hs u) (plane_corner s hu) hE

theorem free_chiral_exists_iff (m r q E : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    (∃ Ψ : DiracField n, Ψ ≠ 0 ∧ Chiral s Ψ ∧ Eigen m r q 0 E Ψ) ↔
      ∃ u : Fin 3 → ℝ, Allowed n u ∧ s*E = m + r*(3 - ∑ i, u i) := by
  constructor
  · rintro ⟨Ψ,hn,hc,he⟩
    let F : DiracField n →+ ℂ :=
      { toFun := innerD Ψ
        map_zero' := by simp [innerD, diracInner, pairInner]
        map_add' := innerD_add Ψ }
    have hf : F Ψ ≠ 0 := by
      change innerD Ψ Ψ ≠ 0
      rw [innerD_self, Complex.ofReal_ne_zero]
      exact (normD2_pos hn).ne'
    obtain ⟨U,u,nu,_,cu,eu,hu⟩ := select_corner hs hc he F hf
    exact ⟨u,⟨hu.1, fun _ h => hu.even_of_minus nu h⟩,hu.energy hs nu cu eu⟩
  · rintro ⟨u,hu,hE⟩
    exact ⟨plane n s u,plane_ne s u,plane_chiral n hs u,plane_eigen q hs hu hE⟩

end SeedCore.V5.B7Wilson

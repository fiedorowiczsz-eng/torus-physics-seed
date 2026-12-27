import SeedCore.V5.Green.B8DeltaLattice

/-!
Symmetry of the periodic point Green function and the local equation
for each component of its electrostatic field.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {m : ℕ}

def chargeGreen (p : Tor m) : ScalarField (side m) := lapGreen (neutralPoint p)

theorem chargeGreen_zero_mean (p : Tor m) : (∑ i, chargeGreen p i) = 0 :=
  sum_lapGreen _

theorem lap_chargeGreen (p : Tor m) : lap (chargeGreen p) = neutralPoint p :=
  lap_lapGreen (sum_neutralPoint p)

@[simp] theorem after_before_node (i : Tor m) (a : Fin 3) : after a (before a i) = i :=
  (translation (n := side m) a).apply_symm_apply i

@[simp] theorem before_after_node (i : Tor m) (a : Fin 3) : before a (after a i) = i :=
  (translation (n := side m) a).symm_apply_apply i

theorem lap_centered (u : ScalarField (side m)) (i : Tor m) :
    lap u i = ∑ a, (2 * u i - u (after a i) - u (before a i)) := by
  unfold lap divergence
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [diff, electro, after_before_node]
  ring

/-- Reflection in a coordinate plane through the pole, modulo the period. -/
def mirror (p : Tor m) (a : Fin 3) (i : Tor m) : Tor m :=
  Function.update i a (p a + p a - i a)

theorem mirror_involutive (p : Tor m) (a : Fin 3) : Function.Involutive (mirror p a) := by
  intro i
  simp [mirror]

theorem mirror_fix (p i : Tor m) (a : Fin 3) (hi : i a = p a) : mirror p a i = i := by
  unfold mirror
  rw [show p a + p a - i a = i a by rw [hi, add_sub_cancel_right]]
  exact Function.update_eq_self _ _

theorem mirror_after_axis (p i : Tor m) (a : Fin 3) :
    mirror p a (after a i) = before a (mirror p a i) := by
  simp only [mirror, after, before, Function.update_self, Function.update_idem]
  congr 1
  abel

theorem mirror_before_axis (p i : Tor m) (a : Fin 3) :
    mirror p a (before a i) = after a (mirror p a i) := by
  simp only [mirror, after, before, Function.update_self, Function.update_idem]
  congr 1
  abel

theorem mirror_lap (p : Tor m) (a : Fin 3) (u : ScalarField (side m)) (i : Tor m) :
    lap (u ∘ mirror p a) i = lap u (mirror p a i) := by
  rw [lap_centered, lap_centered]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst b
    simp only [Function.comp_apply, mirror_after_axis, mirror_before_axis]
    ring
  · have h₁ : mirror p a (after b i) = after b (mirror p a i) := by
      simp only [mirror, after, Function.update_of_ne hab, Function.update_of_ne (Ne.symm hab)]
      exact Function.update_comm (Ne.symm hab) _ _ _
    have h₂ : mirror p a (before b i) = before b (mirror p a i) := by
      simp only [mirror, before, Function.update_of_ne hab, Function.update_of_ne (Ne.symm hab)]
      exact Function.update_comm (Ne.symm hab) _ _ _
    simp only [Function.comp_apply, h₁, h₂]

theorem chargeGreen_mirror (p : Tor m) (a : Fin 3) :
    chargeGreen p ∘ mirror p a = chargeGreen p := by
  have he := mirror_involutive p a
  apply lapGreen_unique
  · exact (Equiv.sum_comp (he.toPerm _) (chargeGreen p)).trans (chargeGreen_zero_mean p)
  · funext i
    rw [mirror_lap, lap_chargeGreen]
    have hi : mirror p a i = p ↔ i = p := by
      conv_lhs => rhs; rw [← mirror_fix p p a rfl]
      exact he.injective.eq_iff
    simp only [neutralPoint, siteCharge_eq, hi]

theorem lap_electro_component (u : ScalarField (side m)) (i : Tor m) (a : Fin 3) :
    lap (electro u a) i = lap u i - lap u (after a i) := by
  rw [lap_centered, lap_centered, lap_centered, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [electro, after_comm a b i, after_before_comm a b i]
  ring

theorem chargeGreen_field_equation (p i : Tor m) (a : Fin 3) :
    lap (electro (chargeGreen p) a) i = siteCharge p i - siteCharge p (after a i) := by
  rw [lap_electro_component, lap_chargeGreen]
  unfold neutralPoint
  ring

theorem chargeGreen_field_odd (p i : Tor m) (a : Fin 3) (hi : i a = p a) :
    electro (chargeGreen p) a (before a i) = -electro (chargeGreen p) a i := by
  have he := congrFun (chargeGreen_mirror p a) (after a i)
  simp only [Function.comp_apply, mirror_after_axis, mirror_fix p i a hi] at he
  simp only [electro, after_before_node, he]
  ring

end SeedCore.V5.B8Delta

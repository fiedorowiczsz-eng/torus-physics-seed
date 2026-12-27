import SeedCore.V5.Zeeman.B7WilsonBase

/-!
# B7.2. Algebra świadka prostego

W ustalonym sektorze dwóch translacji poprzecznych znakami są y,z.
Po przejściu do sum i różnic składowych Weyla pozostają dwa układy po
sześć niewiadomych. Odbicie w pierwszej osi rozdziela każdy z nich
na dwa układy trójwymiarowe. Rachunek jest prowadzony nad ℂ.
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

namespace SimpleExample

abbrev Triple := Fin 3 → ℂ

/-- Dwa bloki różniące się znakiem t w części spinowej. -/
def Block (y z t : ℂ) (u v : Triple) : Prop :=
  (2 - 2*y + 2*z) * u 0 - u 1 - u 2 - v 1 + v 2 = 0 ∧
  -u 0 + (2 - 2*z) * u 1 + u 2 + v 0 + 2*t*v 1 + v 2 = 0 ∧
  -u 0 + u 1 + (2 - 2*z) * u 2 - v 0 - v 1 - 2*t*v 2 = 0 ∧
  (18 - 2*y + 2*z) * v 0 - v 1 - v 2 - u 1 + u 2 = 0 ∧
  -v 0 + (18 - 2*z) * v 1 + v 2 + u 0 - 2*t*u 1 + u 2 = 0 ∧
  -v 0 + v 1 + (18 - 2*z) * v 2 - u 0 - u 1 + 2*t*u 2 = 0

def TripleEq (a b d t u p w : ℂ) : Prop :=
  a*u - p - w = 0 ∧
  -2*u + (b+1)*p + (2*t-1)*w = 0 ∧
  2*u + (1-2*t)*p + (d-1)*w = 0

def minor (a b d t : ℂ) : ℂ :=
  (a*(b+1)-2)*(d+2*t-2) - (2*t-b-2)*(2+a*(1-2*t))

theorem triple_zero {a b d t u p w : ℂ} (h : TripleEq a b d t u p w)
    (hne : minor a b d t ≠ 0) : u = 0 ∧ p = 0 ∧ w = 0 := by
  obtain ⟨h0,h1,h2⟩ := h
  have he : (a*(b+1)-2)*u + (2*t-b-2)*w = 0 := by
    linear_combination h1 + (b+1)*h0
  have hf : (2+a*(1-2*t))*u + (d+2*t-2)*w = 0 := by
    linear_combination h2 + (1-2*t)*h0
  have hu : minor a b d t * u = 0 := by
    unfold minor
    linear_combination (d+2*t-2)*he - (2*t-b-2)*hf
  have hw : minor a b d t * w = 0 := by
    unfold minor
    linear_combination (a*(b+1)-2)*hf - (2+a*(1-2*t))*he
  have hu0 := (mul_eq_zero.mp hu).resolve_left hne
  have hw0 := (mul_eq_zero.mp hw).resolve_left hne
  exact ⟨hu0, by simpa [hu0, hw0] using h0, hw0⟩

theorem block_triples {y z t : ℂ} {u v : Triple} (h : Block y z t u v) :
    TripleEq (2-2*y+2*z) (2-2*z) (18-2*z) t (u 0) (u 1+u 2) (v 1-v 2) ∧
    TripleEq (18-2*y+2*z) (18-2*z) (2-2*z) (-t) (v 0) (v 1+v 2) (u 1-u 2) := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linear_combination h0
  · linear_combination h1 + h2
  · linear_combination h4 - h5
  · linear_combination h3
  · linear_combination h4 + h5
  · linear_combination h1 - h2

theorem minor_cases {y z t : ℂ} (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (ht : t = 1 ∨ t = -1) :
    minor (18-2*y+2*z) (18-2*z) (2-2*z) (-t) ≠ 0 ∧
    (minor (2-2*y+2*z) (2-2*z) (18-2*z) t ≠ 0 ∨ y = 1 ∧ z = 1 ∧ t = 1) := by
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> rcases ht with rfl | rfl <;>
    norm_num [minor]

/-- W bloku osobliwym u jest stałe, v jest zerowe. Wszystkie pozostałe
bloki mają jądro trywialne. -/
theorem solve_block {y z t : ℂ} (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (ht : t = 1 ∨ t = -1)
    {u v : Triple} (h : Block y z t u v) :
    (∀ i, u i = u 0) ∧ (∀ i, v i = 0) ∧
      (u 0 = 0 ∨ y = 1 ∧ z = 1 ∧ t = 1) := by
  obtain ⟨he, ho⟩ := block_triples h
  obtain ⟨hdo, hde⟩ := minor_cases hy hz ht
  obtain ⟨hv, hvp, hum⟩ := triple_zero ho hdo
  have hf : u 1 + u 2 = 2*u 0 ∧ v 1 - v 2 = 0 ∧
      (u 0 = 0 ∨ y = 1 ∧ z = 1 ∧ t = 1) := by
    rcases hde with hne | ⟨rfl,rfl,rfl⟩
    · obtain ⟨hu, hup, hvm⟩ := triple_zero he hne
      exact ⟨by rw [hu, hup, mul_zero], hvm, Or.inl hu⟩
    · obtain ⟨ha, _, hc⟩ := he
      refine ⟨?_, ?_, Or.inr ⟨rfl,rfl,rfl⟩⟩
      · linear_combination -(15/16)*ha - (1/16)*hc
      · linear_combination (1/16)*hc - (1/16)*ha
  obtain ⟨hup, hvm, ht0⟩ := hf
  refine ⟨?_, ?_, ht0⟩
  · intro i
    fin_cases i
    · rfl
    · change u 1 = u 0
      linear_combination (hup + hum) / 2
    · change u 2 = u 0
      linear_combination (hup - hum) / 2
  · intro i
    fin_cases i
    · exact hv
    · change v 1 = 0
      linear_combination (hvp + hvm) / 2
    · change v 2 = 0
      linear_combination (hvp - hvm) / 2

end SimpleExample

end SeedCore.V5.B7Wilson

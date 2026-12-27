import SeedCore.V5.Zeeman.B7Color
import SeedCore.V5.Zeeman.B7Dual
import SeedCore.V5.Rellich.B7RelAlong
import SeedCore.V5.Rellich.B7RelCounter
import SeedCore.V5.Rellich.B7RelEntries
import SeedCore.V5.Zeeman.B7WilsonBand
import SeedCore.V5.Zeeman.B7WilsonCounterexamples
import SeedCore.V5.Zeeman.B7WilsonFormula
import SeedCore.V5.Zeeman.B7WilsonGauge
import SeedCore.V5.Zeeman.B7WilsonSharp
import SeedCore.V5.Zeeman.B7WilsonV4

/-!
# Rellich, Hellmann–Feynman and the Wilson response

B7Rel constructs the branch by the implicit function theorem. B7Applied.slope
computes its exact derivative without normalizing the input vector.
B7Applied.analytic_simple realizes a nonzero response. The theorem below
determines all slopes of a simple chiral level under link perturbations
of unit supremum norm or less. Directions are arbitrary real link arrays.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open Filter Topology
open scoped InnerProductSpace ContDiff

namespace SeedCore.V5.B7Envelope
open B7Rel B7Wilson B7Applied
variable {n : Fin 3 → ℕ}

variable [∀ b, NeZero (n b)]

theorem attainable {m r q E s : ℝ} {Ψ : DiracField n} {A : LinkArray n}
    (hn : Ψ ≠ 0) (he : Eigen m r q A E Ψ)
    (hr : Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap (E:ℂ)) = 1)
    (hs : s^2 = 1) (hc : Chiral s Ψ) (d : ℝ) :
    (∃ (D : LinkArray n) (e : ℝ → ℝ) (v : ℝ → Hilbert n), ‖D‖ ≤ 1 ∧
       WilsonBranch ω m r q (path A D) 0 E Ψ e v ∧ HasDerivAt e d 0) ↔
      |d| ≤ |r*q| / normD2 Ψ * total (orbital q A Ψ) := by
  let a := -(s*r*q) / normD2 Ψ
  have ha : |a| = |r*q| / normD2 Ψ := by
    have hh : |s| = 1 := by nlinarith [sq_abs s,abs_nonneg s]
    rw [show a = -(s*(r*q)) / normD2 Ψ by rw [← mul_assoc],
      abs_div,abs_neg,abs_mul,hh,one_mul,abs_of_pos (normD2_pos hn)]
  rw [← ha,← interval]
  constructor
  · rintro ⟨D,e,v,hD,hv,hder⟩
    have h := (slope hv (path_hasDerivAt A D 0) hs hc).1
    rw [path_zero,shift,mul_div_right_comm] at h
    exact ⟨D,hD,h.unique hder⟩
  · rintro ⟨D,hD,rfl⟩
    obtain ⟨e,v,hv,h,_⟩ := analytic_wilson hn he hr hs hc D
    rw [shift,mul_div_right_comm] at h
    exact ⟨D,e,v,hD,hv,h⟩

end SeedCore.V5.B7Envelope

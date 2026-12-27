import SeedCore.V5.Zeeman.B7WilsonHF

/-!
# B7.2. Dwa znaki we wzorze dla pochodnej operatora v4

Wersje z rozwiniętą sumą przyjmują bezpośrednio βΨ=Ψ lub βΨ=−Ψ.
Oba operatory są różniczkowane po rzeczywistym parametrze B.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {A : ℝ → LinkArray n} {D : LinkArray n} {t : ℝ} {Ψ : DiracField n}

theorem zeeman_deriv (m r q : ℝ) (hA : HasDerivAt A D t) {s : ℝ}
    (hs : s^2 = 1) (hc : Chiral s Ψ) :
    innerD Ψ (deriv (fun B => diracWilsonH m r q (A B) Ψ) t) =
      innerD Ψ (deriv (fun B => wilsonPart r q (A B) Ψ) t) ∧
    innerD Ψ (deriv (fun B => wilsonPart r q (A B) Ψ) t) =
      (shift s r q (A t) D Ψ : ℂ) := by
  rw [(diracWilsonH_hasDerivAt m r q hA Ψ).deriv, (wilsonPart_hasDerivAt r q hA Ψ).deriv,
    chiral_dH r q (A t) D hs hc, chiral_dWilson r q (A t) D hc]
  exact ⟨rfl,rfl⟩

theorem expectation_plus (m r q : ℝ) (hA : HasDerivAt A D t) (hβ : betaD Ψ = Ψ) :
    innerD Ψ (deriv (fun B => diracWilsonH m r q (A B) Ψ) t) =
      innerD Ψ (deriv (fun B => wilsonPart r q (A B) Ψ) t) ∧
    innerD Ψ (deriv (fun B => wilsonPart r q (A B) Ψ) t) =
      ((-(r*q) * ∑ a, ∑ x, D a x *
        (star (gridLink q (A t) a x) * diracInner (Ψ x) (Ψ (after a x))).im : ℝ) : ℂ) := by
  have hc : Chiral 1 Ψ := by rw [Chiral, Complex.ofReal_one, one_smul, hβ]
  simpa only [shift, linkSum, orbital, one_mul] using
    zeeman_deriv m r q hA (by norm_num : (1 : ℝ)^2 = 1) hc

theorem expectation_minus (m r q : ℝ) (hA : HasDerivAt A D t) (hβ : betaD Ψ = -Ψ) :
    innerD Ψ (deriv (fun B => diracWilsonH m r q (A B) Ψ) t) =
      innerD Ψ (deriv (fun B => wilsonPart r q (A B) Ψ) t) ∧
    innerD Ψ (deriv (fun B => wilsonPart r q (A B) Ψ) t) =
      ((r*q * ∑ a, ∑ x, D a x *
        (star (gridLink q (A t) a x) * diracInner (Ψ x) (Ψ (after a x))).im : ℝ) : ℂ) := by
  have hc : Chiral (-1) Ψ := by
    rw [Chiral, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, hβ]
  simpa only [shift, linkSum, orbital, neg_mul, one_mul, neg_neg] using
    zeeman_deriv m r q hA (by norm_num : (-1 : ℝ)^2 = 1) hc

theorem zeeman_deriv_zero_iff (m r q : ℝ) (hA : HasDerivAt A D t) {s : ℝ}
    (hs : s^2 = 1) (hc : Chiral s Ψ) :
    innerD Ψ (deriv (fun B => diracWilsonH m r q (A B) Ψ) t) = 0 ↔
      r = 0 ∨ q = 0 ∨
      (∑ a, ∑ x, D a x *
        (star (gridLink q (A t) a x) * diracInner (Ψ x) (Ψ (after a x))).im) = 0 := by
  rw [(diracWilsonH_hasDerivAt m r q hA Ψ).deriv]
  exact chiral_dH_zero_iff r q (A t) D hs hc

end SeedCore.V5.B7Wilson

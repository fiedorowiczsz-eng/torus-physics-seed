import SeedCore.V5.Zeeman.B7WilsonFormula
import SeedCore.V5.Zeeman.B7WilsonV4
import SeedCore.V5.Zeeman.B7WilsonSharp
import SeedCore.V5.Zeeman.B7WilsonCounterexamples
import SeedCore.V5.Zeeman.B7WilsonGauge
import SeedCore.V5.Zeeman.B7WilsonBand
import SeedCore.V5.Zeeman.B7WilsonSimpleUnit

/-!
# B7.2. Testy niezależnych szczególnych przypadków

Sprawdzamy oba końce jednego łącza, obie wartości β, pochodną uzyskaną
z dubletu v4, wpływ cechowania, rozmiar torusa i normalizację w ℓ².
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

namespace Tests
open SeedCore.L3_LatticeHodge

abbrev cube : Fin 3 → ℕ := fun _ => 3

def oneLayer : LinkArray cube :=
  fun a x => if a = 0 ∧ x 0 = 0 then 1 else 0

def testState (s : ℝ) : DiracField cube := pack s (fun _ => (1,0))

def sample (s : ℝ) : DiracField cube :=
  deriv (fun B => wilsonPart 2 3 (path 0 oneLayer B) (testState s)) 0

theorem sample_eq (s : ℝ) : sample s = dWilson 2 3 0 oneLayer (testState s) := by
  have hh := wilsonPart_hasDerivAt 2 3 (path_hasDerivAt 0 oneLayer 0) (testState s)
  rw [path_zero] at hh
  exact hh.deriv

/-- Przy q = 3 i r = 2 składowe na końcach aktywnego łącza mają
przeciwne znaki. Zmiana sektora β znowu odwraca oba znaki. -/
theorem ends (s : ℝ) :
    (sample s 0).1.1 = 3 * Complex.I * s ∧
    (sample s (after 0 0)).1.1 = -(3 * Complex.I * s) := by
  rw [sample_eq]
  constructor <;> norm_num [dWilson, dLap_explicit, Fin.sum_univ_three, right, testState,
    pack, gridLink_zero, oneLayer, before_after, before, after, show (0 : Fin 3) - 1 = 2 by rfl]

theorem positive_beta : (sample 1 0).1.1 = 3 * Complex.I := by
  simpa using (ends 1).1

theorem negative_beta : (sample (-1) 0).1.1 = -(3 * Complex.I) := by
  simpa using (ends (-1)).1

/-- Zmieniamy równocześnie znak ładunku, znak chiralności i wybór
gałęzi. Niezależny rachunek przez dublet v4 daje nachylenie +12. -/
theorem doublet_check :
    shift (-1) 2 (-3) 0 FreeSplit.direction (FreeSplit.state (-1) (-1)) =
      12 * normD2 (FreeSplit.state (-1) (-1)) := by
  have hs : (-1 : ℝ)^2 = 1 := by norm_num
  have hh := hf_v4_chiral (m := 5) (r := 2) (q := -3)
    FreeSplit.field_deriv (hasDerivAt_const (0 : ℝ) (FreeSplit.state (-1) (-1)))
    (FreeSplit.energy_deriv (-1) (-1) 5 2 (-3))
    (Filter.Eventually.of_forall (FreeSplit.branch hs (Or.inr rfl) 5 2 (-3)))
    hs (FreeSplit.state_chiral hs (-1))
  rw [FreeSplit.field_zero] at hh
  unfold shift
  norm_num at hh ⊢
  exact hh.symm

/-- Przy E = 0 punkt wewnętrzny o ujemnej masie daje odpowiedź.
Dalsze zmniejszenie masy do drugiego krańca znowu ją wyklucza. -/
theorem mass_test :
    (∃ (A D : LinkArray FreeSplit.cube) (Ψ : DiracField FreeSplit.cube),
      Ψ ≠ 0 ∧ Chiral 1 Ψ ∧ Eigen (-5) 1 (-2) A 0 Ψ ∧
        innerD Ψ (dWilson 1 (-2) A D Ψ) ≠ 0) ∧
    ¬(∃ (A D : LinkArray FreeSplit.cube) (Ψ : DiracField FreeSplit.cube),
      Ψ ≠ 0 ∧ Chiral 1 Ψ ∧ Eigen (-6) 1 (-2) A 0 Ψ ∧
        innerD Ψ (dWilson 1 (-2) A D Ψ) ≠ 0) := by
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  rw [FreeSplit.zero_response_iff _ _ _ hs, FreeSplit.zero_response_iff _ _ _ hs]
  norm_num

/-- Suma stanów z przeciwnymi nachyleniami ma zerową przekątną
dla wszystkich kierunków, mimo że nie leży na ciągłej gałęzi rozszczepienia. -/
theorem sum_diagonal_zero (D : LinkArray FreeSplit.cube) :
    innerD FreeSplit.superposition (dH 1 1 0 D FreeSplit.superposition) = 0 := by
  let f (x : Sites FreeSplit.cube) : ℝ :=
    if x 0 = 0 then (if x 1 = 0 then 2 else 0) else (if x 1 = 0 then 0 else -2)
  have he (x : Sites FreeSplit.cube) :
      FreeSplit.superposition x = (((f x : ℂ),0),((f x : ℂ),0)) := by
    simp only [FreeSplit.superposition, FreeSplit.state, pack, FreeSplit.mode,
      FreeSplit.phases, Pi.add_apply, f]
    split_ifs <;> norm_num
  have ho : orbital 1 0 FreeSplit.superposition = 0 := by
    funext a x
    rw [orbital, gridLink_zero, star_one, one_mul, he, he]
    simp [diracInner, pairInner, Complex.mul_im]
  exact (all_directions_zero_iff 1 1 0 (by norm_num : (1 : ℝ)^2 = 1)
    FreeSplit.superposition_chiral).mpr (Or.inr (Or.inr ho)) D

abbrev prism : Fin 3 → ℕ := ![2,2,3]

instance prism_pos (a : Fin 3) : NeZero (prism a) := by
  fin_cases a <;> exact ⟨by decide⟩

def staggered : LinkArray prism :=
  fun a x => if a = 0 then checker 0 1 x else 0

theorem staggered_flux : HasAlternatingFlux staggered := by
  have h0 : Even (prism 0) := by decide
  have h1 : Even (prism 1) := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨0,1,h01,h0,h1,?_⟩
  rw [alternatingFlux_eq staggered h01 h0 h1]
  have hx (x : Sites prism) : (staggered 0 x - staggered 1 x) * checker 0 1 x = 1 := by
    simpa [staggered, sq] using checker_sq 0 1 x
  simp_rw [hx]
  positivity

/-- Dwie osie są parzyste. Sprawdzamy jednocześnie istnienie na
pierwszej i brak odpowiedzi na drugiej powłoce wewnętrznej. -/
theorem prism_test :
    (∃ Ψ : DiracField prism, Ψ ≠ 0 ∧ Chiral (-1) Ψ ∧ Eigen 1 2 1 0 (-5) Ψ ∧
      innerD Ψ (dH 2 1 0 staggered Ψ) ≠ 0) ∧
    (∀ Ψ : DiracField prism, Chiral (-1) Ψ → Eigen 1 2 1 0 (-9) Ψ →
      innerD Ψ (dH 2 1 0 staggered Ψ) = 0) := by
  have hs : (-1 : ℝ)^2 = 1 := by norm_num
  constructor
  · exact (free_response_iff 1 2 1 (-5) staggered hs).mpr
      ⟨by norm_num, by norm_num, staggered_flux, Or.inl (by norm_num)⟩
  · intro Ψ hc he
    by_contra hd
    obtain ⟨_,_,_,h⟩ := free_flux_necessary hs hc he hd
    rcases h with h | ⟨_,h⟩
    · norm_num at h
    · exact (show ¬Even (prism 2) by decide) (h 2)

open SimpleExample

/-- Dodanie dowolnego gradientu do pola Landaua pozostawia tę samą
wartość w prostym stanie własnym, niezależnie od szwu torusa. -/
theorem gauge_test (p : Sites box → ℝ) :
    inner ℂ initial (dHam 1 1 background (landau + gradient p) initial) = (-1/3 : ℂ) := by
  rw [← initial_slope, initial, tangent, unitVector_dHam, unitVector_dHam]
  have hh := at_four.gradient_no_go p
  have hadd (J : LinkArray box) : linkSum (landau + gradient p) J =
      linkSum landau J + linkSum (gradient p) J := by
    simp only [linkSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [dH_current] at hh
  rw [dH_current, dH_current, hadd, mul_add, Complex.ofReal_add, hh, add_zero]

theorem normalized_deriv :
    (inner ℂ initial (deriv family 0 initial)).re = -1/3 := by
  rw [family_deriv.deriv, initial_slope]
  norm_num

end Tests

end SeedCore.V5.B7Wilson

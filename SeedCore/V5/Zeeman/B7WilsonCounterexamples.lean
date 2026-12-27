import SeedCore.V5.Zeeman.B7WilsonFreeSplit
import SeedCore.V5.Zeeman.B7WilsonFreeNoGo
import SeedCore.V5.Zeeman.B7WilsonDegeneracy

/-!
# B7.2. Trzy różne pytania o niezerowy wkład w tle zerowym

Najpierw wektor próbny, który nie jest stanem własnym. Następnie dokładne
gałęzie własne przy zaburzeniu z naprzemiennym strumieniem. Wreszcie suma
stanów z przecięcia, przez którą nie przechodzi żadna ciągła gałąź.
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

open Filter

namespace Trial

abbrev cube : Fin 3 → ℕ := fun _ => 3

def u : WeylField cube := fun x => (![1, Complex.I, 0] (x 0), 0)

def Ψ : DiracField cube := pack 1 u

def D : LinkArray cube := fun a x => if a = 0 then ((x 1).val : ℝ) else 0

def p : Sites cube := fun a => if a = 1 then 1 else 0

theorem transverse : Transverse D :=
  transverse_landau (show (0 : Fin 3) ≠ 1 by decide) (fun j => (j.val : ℝ))

theorem chiral : Chiral 1 Ψ := chiral_pack (by norm_num) _

theorem not_eigen (m r q E : ℝ) : ¬ Eigen m r q 0 E Ψ := by
  intro he
  have hn := free_chiral_neighbors (by norm_num : (1 : ℝ)^2 = 1) chiral he 0 0
  have hh : Complex.I = 0 := congrArg (fun z : DiracSpinor => z.1.1) hn
  exact Complex.I_ne_zero hh

theorem moment : 0 < linkSum D (orbital 1 0 Ψ) := by
  have hf (x : Sites cube) : orbital 1 0 Ψ 0 x = if x 0 = 0 then 2 else 0 := by
    simp only [orbital, Ψ, pack, diracInner, pairInner, gridLink_zero, star_one, one_mul,
      Complex.ofReal_one, one_smul, u, after, Function.update_self]
    generalize (x 0 : Fin 3) = i
    fin_cases i <;> norm_num [show (1 : Fin 3) + 1 = 2 by rfl, show (2 : Fin 3) + 1 = 0 by rfl]
  simp only [linkSum, Fin.sum_univ_three, D, hf]
  norm_num
  refine Finset.sum_pos' (fun x _ => ?_) ⟨p, Finset.mem_univ _, ?_⟩
  · split <;> positivity
  · norm_num [p]

theorem vector_only :
    Transverse D ∧ Chiral 1 Ψ ∧ (∀ m r q E, ¬Eigen m r q 0 E Ψ) ∧
    innerD Ψ (dWilson 1 1 0 D Ψ) ≠ 0 := by
  refine ⟨transverse, chiral, not_eigen, ?_⟩
  rw [chiral_dWilson 1 1 0 D chiral, ne_eq, Complex.ofReal_eq_zero]
  simpa [shift] using moment.ne'

end Trial

namespace FreeSplit

theorem flux_direction : flux direction 0 1 0 = 4 := by
  norm_num [flux, direction, after, parity]

theorem solenoidal : divergence direction = 0 := by
  funext x
  simp only [divergence, diff, reversed, Pi.zero_apply]
  simp only [Fin.sum_univ_three, direction]
  ring

theorem not_transverse : ¬Transverse direction := by
  intro h
  have hh := h 0 0
  rw [reversed] at hh
  norm_num [direction, parity] at hh

theorem response {s τ : ℝ} (hs : s ^ 2 = 1) (hτ : τ = 1 ∨ τ = -1) (r q : ℝ) :
    innerD (state s τ) (dWilson r q 0 direction (state s τ)) =
      ((-2*s*r*τ*q : ℝ) : ℂ) * (normD2 (state s τ) : ℂ) := by
  have hh := projected_hf (m := 0) (r := r) (q := q) (Ψ := fun _ => state s τ)
    field_deriv continuousAt_const (energy_deriv s τ 0 r q)
    (Eventually.of_forall (branch hs hτ 0 r q)) (state s τ) (branch hs hτ 0 r q 0)
  rw [field_zero, dH, innerD_add, chiral_kinetic_zero q 0 direction hs (state_chiral hs τ)
    (state_chiral hs τ), zero_add, innerD_self] at hh
  exact hh

theorem response_ne {s τ : ℝ} (hs : s ^ 2 = 1) (hτ : τ = 1 ∨ τ = -1)
    {r q : ℝ} (hr : r ≠ 0) (hq : q ≠ 0) :
    innerD (state s τ) (dWilson r q 0 direction (state s τ)) ≠ 0 := by
  rw [response hs hτ]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    (Complex.ofReal_ne_zero.mpr (normD2_pos (state_ne s τ)).ne')
  have ht : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sign_ne hs)) hr) ht) hq

/-- Przykład obala ogólne zerowanie dla wszystkich kierunków łączy,
nawet przy A = 0 i dla dokładnej gałęzi globalnej. -/
theorem eigen_counterexample (m : ℝ) {s r q : ℝ} (hs : s ^ 2 = 1)
    (hr : r ≠ 0) (hq : q ≠ 0) :
    state s 1 ≠ 0 ∧ Chiral s (state s 1) ∧ Eigen m r q 0 (s*(m+2*r)) (state s 1) ∧
    (∀ B, Eigen m r q (field B) (energy s 1 m r q B) (state s 1)) ∧
    innerD (state s 1) (dWilson r q 0 direction (state s 1)) ≠ 0 ∧
    HasDerivAt (energy s 1 m r q) (-2*s*r*q) 0 ∧
    2 ≤ Module.finrank ℂ
      (Module.End.eigenspace (operator m r q (0 : LinkArray cube)).toLinearMap
        ((s*(m+2*r) : ℝ) : ℂ)) := by
  have he := at_zero hs (τ := 1) (Or.inl rfl) m r q
  exact ⟨state_ne _ _, state_chiral hs _, he, branch hs (Or.inl rfl) m r q,
    response_ne hs (Or.inl rfl) hr hq, by simpa only [mul_one] using energy_deriv s 1 m r q,
    free_rank (state_ne _ _) he⟩

theorem zero_energy_negative_mass :
    Chiral 1 (state 1 1) ∧ Eigen (-2) 1 1 0 0 (state 1 1) ∧
    innerD (state 1 1) (dWilson 1 1 0 direction (state 1 1)) ≠ 0 ∧
    HasDerivAt (energy 1 1 (-2) 1 1) (-2) 0 := by
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  refine ⟨state_chiral hs 1, ?_, response_ne hs (Or.inl rfl) (by norm_num) (by norm_num), ?_⟩
  · have h := at_zero hs (τ := 1) (Or.inl rfl) (-2) 1 1
    norm_num at h
    exact h
  · simpa only [mul_one] using energy_deriv 1 1 (-2) 1 1

def superposition : DiracField cube := state 1 1 + state 1 (-1)

theorem superposition_chiral : Chiral 1 superposition := by
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  change betaD (state 1 1) + betaD (state 1 (-1)) =
    ((1 : ℝ) : ℂ) • (state 1 1 + state 1 (-1))
  rw [smul_add, show betaD (state 1 1) = _ from state_chiral hs 1,
    show betaD (state 1 (-1)) = _ from state_chiral hs (-1)]

theorem superposition_no_branch :
    Eigen 2 1 1 0 4 superposition ∧ superposition ≠ 0 ∧
      ¬∃ (Z : ℝ → DiracField cube) (L : ℝ → ℝ), Z 0 = superposition ∧
        ContinuousAt Z 0 ∧ ∀ᶠ B in 𝓝 (0 : ℝ), Eigen 2 1 1 (field B) (L B) (Z B) := by
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  have hh := split_sum_no_branch (m := 2) (r := 1) (q := 1)
    (X := fun _ => state 1 1) (Y := fun _ => state 1 (-1)) field_deriv
    continuousAt_const continuousAt_const (energy_deriv 1 1 2 1 1) (energy_deriv 1 (-1) 2 1 1)
    (Eventually.of_forall (branch hs (Or.inl rfl) 2 1 1))
    (Eventually.of_forall (branch hs (Or.inr rfl) 2 1 1))
    (by norm_num [energy]) (by norm_num) (state_ne _ _) (state_ne _ _)
  have he : energy 1 1 2 1 1 0 = 4 := by norm_num [energy]
  rw [field_zero, he] at hh
  exact hh

end FreeSplit

end SeedCore.V5.B7Wilson

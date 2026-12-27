import SeedCore.V5.Zeeman.B7WilsonModes

/-!
# B7.2. Dwie dokładne gałęzie przez zdegenerowaną energię przy A = 0

Na torusie 2 × 2 × 2 kierunek łączy ma naprzemienny strumień.
Znaki τ = ±1 wybierają dwa wektory w tym samym sektorze β.
Obliczenie działa dla każdego B i dowolnych m,r,q.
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

namespace FreeSplit

abbrev cube : Fin 3 → ℕ := fun _ => 2

def parity (i j : Fin 2) : ℝ := if i = j then 1 else -1

def phases (τ : ℝ) (i j : Fin 2) : ℂ :=
  if i = 0 then (if j = 0 then 1 else -(τ : ℂ) * Complex.I)
  else (if j = 0 then (τ : ℂ) * Complex.I else -1)

def mode (τ : ℝ) : WeylField cube := fun x => (phases τ (x 0) (x 1), 0)

def state (s τ : ℝ) : DiracField cube := pack s (mode τ)

def direction : LinkArray cube
  | 0, x => parity (x 0) (x 1)
  | 1, x => -parity (x 0) (x 1)
  | 2, _ => 0

def field (B : ℝ) : LinkArray cube := B • direction

def energy (s τ m r q B : ℝ) : ℝ := s * (m + 2*r*(1 - τ * Real.sin (q*B)))

theorem parity_cases (i j : Fin 2) : parity i j = 1 ∨ parity i j = -1 := by
  unfold parity
  split <;> simp

theorem flip (i j : Fin 2) :
    parity (i+1) j = -parity i j ∧ parity i (j+1) = -parity i j := by
  fin_cases i <;> fin_cases j <;> norm_num [parity, show (1 : Fin 2) + 1 = 0 by rfl]

theorem phases_shift {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (i j : Fin 2) :
    phases τ (i+1) j = (τ : ℂ) * Complex.I * (parity i j : ℂ) * phases τ i j ∧
    phases τ i (j+1) = -((τ : ℂ) * Complex.I * (parity i j : ℂ)) * phases τ i j := by
  rcases hτ with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    norm_num [phases, parity, show (1 : Fin 2) + 1 = 0 by rfl, Complex.I_mul_I]

theorem mode_shift {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (x : Sites cube) :
    mode τ (after 0 x) = ((τ : ℂ) * Complex.I * (parity (x 0) (x 1) : ℂ)) • mode τ x ∧
    mode τ (after 1 x) = (-((τ : ℂ) * Complex.I * (parity (x 0) (x 1) : ℂ))) • mode τ x ∧
    mode τ (after 2 x) = mode τ x := by
  have hp := phases_shift hτ (x 0) (x 1)
  simp [mode, after, hp.1, hp.2]

theorem state_chiral {s : ℝ} (hs : s ^ 2 = 1) (τ : ℝ) : Chiral s (state s τ) :=
  chiral_pack hs _

theorem state_ne (s τ : ℝ) : state s τ ≠ 0 := by
  intro h
  have hh : phases τ 0 0 = 0 := congrArg (fun u : DiracSpinor => u.1.1) (congrFun h 0)
  simp [phases] at hh

theorem before_eq_after (a : Fin 3) (x : Sites cube) : before a x = after a x := by
  have hf : ∀ i : Fin 2, i - 1 = i + 1 := by decide
  unfold before after
  rw [hf (x a)]

theorem reversed (a : Fin 3) (x : Sites cube) :
    direction a (before a x) = -direction a x := by
  rw [before_eq_after]
  fin_cases a
  · simpa [direction, after] using (flip (x 0) (x 1)).1
  · simp [direction, after, (flip (x 0) (x 1)).2]
  · simp [direction]

theorem reverse_link (q B : ℝ) (a : Fin 3) (x : Sites cube) :
    gridLink q (field B) a (before a x) = star (gridLink q (field B) a x) := by
  simp only [gridLink, field, Pi.smul_apply, smul_eq_mul, reversed, mul_neg, phase_neg]

theorem kin_zero (q B : ℝ) (u : WeylField cube) : weylKin 1 q (field B) u = 0 := by
  funext x
  refine Finset.sum_eq_zero fun a _ => ?_
  have hp : pauli a 0 = 0 := by simpa using pauli_smul a 0 0
  rw [covDiff, reverse_link, before_eq_after, sub_self, smul_zero, hp, smul_zero]

theorem two_links (τ θ p : ℝ) (hp : p = 1 ∨ p = -1) :
    star (fourierPhase (θ * p)) * ((τ : ℂ) * Complex.I * (p : ℂ)) +
      star (fourierPhase (θ * (-p))) * (-((τ : ℂ) * Complex.I * (p : ℂ))) =
        ((2 * τ * Real.sin θ : ℝ) : ℂ) := by
  rcases hp with rfl | rfl <;>
    simp [fourierPhase_eq, rot, -Complex.ofReal_sin, -Complex.ofReal_cos] <;>
      linear_combination -(2 : ℂ) * τ * (Real.sin θ : ℂ) * Complex.I_sq

theorem lap_eigen {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (q B : ℝ) (x : Sites cube) :
    wilsonLap q (field B) (mode τ) x =
      ((4 * (1 - τ * Real.sin (q*B)) : ℝ) : ℂ) • mode τ x := by
  have hm := mode_shift hτ x
  have hax (a : Fin 3) :
      (2 : ℂ) • mode τ x - star (gridLink q (field B) a x) • mode τ (after a x) -
          gridLink q (field B) a (before a x) • mode τ (before a x) =
        (2 : ℂ) • mode τ x - (2 : ℂ) • (star (gridLink q (field B) a x) • mode τ (after a x)) := by
    rw [reverse_link, before_eq_after, two_smul, two_smul]
    abel
  have h3 : gridLink q (field B) 2 x = 1 := by
    simp [gridLink, field, direction, fourierPhase_eq, rot]
  have h12 :
      star (gridLink q (field B) 0 x) • mode τ (after 0 x) +
        star (gridLink q (field B) 1 x) • mode τ (after 1 x) =
      ((2 * τ * Real.sin (q*B) : ℝ) : ℂ) • mode τ x := by
    rw [hm.1, hm.2.1, smul_smul, smul_smul, ← add_smul]
    simp only [gridLink, field, Pi.smul_apply, smul_eq_mul, direction, ← mul_assoc q B]
    rw [two_links τ (q*B) _ (parity_cases (x 0) (x 1))]
  unfold wilsonLap
  simp_rw [hax]
  rw [Fin.sum_univ_three, hm.2.2, h3, star_one, one_smul, sub_self, add_zero,
    sub_add_sub_comm, ← add_smul (2 : ℂ) 2 (mode τ x), ← smul_add, h12, smul_smul,
    ← sub_smul]
  apply congrArg (fun c : ℂ => c • mode τ x)
  push_cast
  ring

/-- Równanie własne na całej prostej B, nie tylko w zerze. -/
theorem branch {s τ : ℝ} (hs : s ^ 2 = 1) (hτ : τ = 1 ∨ τ = -1) (m r q B : ℝ) :
    Eigen m r q (field B) (energy s τ m r q B) (state s τ) := by
  refine (pack_eigen_iff m r q _ _ hs _).mpr ⟨kin_zero q B _, ?_⟩
  funext x
  rw [massWilsonOp, lap_eigen hτ, Pi.smul_apply, smul_smul, ← add_smul]
  apply congrArg (fun c : ℂ => c • mode τ x)
  rw [energy, ← mul_assoc s s, ← sq, hs]
  push_cast
  ring

theorem field_zero : field 0 = 0 := zero_smul _ _

theorem field_deriv : HasDerivAt field direction 0 :=
  ((hasDerivAt_id' (0 : ℝ)).smul_const direction).congr_deriv (one_smul ℝ _)

theorem at_zero {s τ : ℝ} (hs : s ^ 2 = 1) (hτ : τ = 1 ∨ τ = -1) (m r q : ℝ) :
    Eigen m r q 0 (s * (m + 2*r)) (state s τ) := by
  simpa only [field_zero, energy, mul_zero, Real.sin_zero, sub_zero, mul_one] using
    branch hs hτ m r q 0

theorem energy_deriv (s τ m r q : ℝ) :
    HasDerivAt (energy s τ m r q) (-2*s*r*τ*q) 0 := by
  have h := (Real.hasDerivAt_sin (q*0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul q)
  have hh := ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (h.const_mul τ)).const_mul
    (2*r)).const_add m).const_mul s
  refine hh.congr_deriv ?_
  rw [mul_zero, Real.cos_zero]
  ring

theorem splitting (m r q : ℝ) {s : ℝ} (hs : s ^ 2 = 1) (hr : r ≠ 0) (hq : q ≠ 0) :
    Eigen m r q 0 (s * (m + 2*r)) (state s 1) ∧
    Eigen m r q 0 (s * (m + 2*r)) (state s (-1)) ∧
    deriv (energy s 1 m r q) 0 ≠ deriv (energy s (-1) m r q) 0 := by
  refine ⟨at_zero hs (Or.inl rfl) m r q, at_zero hs (Or.inr rfl) m r q, ?_⟩
  rw [(energy_deriv _ _ _ _ _).deriv, (energy_deriv _ _ _ _ _).deriv]
  have hn := sign_ne hs
  intro h
  have hh : 4*s*r*q = 0 := by linear_combination -h
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hr) hq) hh

end FreeSplit

end SeedCore.V5.B7Wilson

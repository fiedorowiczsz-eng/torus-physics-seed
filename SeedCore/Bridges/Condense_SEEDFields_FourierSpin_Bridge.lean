import SeedCore.Spine
import SeedCore.Bridges.Hilbert_PauliQubit_Bridge
import SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge — Kondensacja wysp `SEED-fields` (Faza Fouriera, Gęstość Spinu i Prąd Kirchhoffa)

Realizuje część kierunku **P4 (`DIR_4_SEED04_CONDENSATION_PROMOTE` / `B2_COVER_TO_M12_FIELDS`)**:
1. Konsoliduje powracające w 61 modułach `SEED-fields` lematy fazowe (`FourierStep.phase_norm`,
   `phase_cancel`) bezpośrednio na kanonicznej rotacji `SeedCore.L0_Seed.rot`.
2. Konsoliduje gęstość spinu (`SpinDiversity.rho_nonneg`) na `L0_Seed.normSq`.
3. Definiuje prąd połączeniowy spinoru `seedLinkCurrent` z cechowanym łącznikiem `U : ℂ`,
   dowodzi jego antysymetrii kierunkowej (`TorusBalance.reverse_im`) oraz globalnego prawa
   Kirchhoffa zerowania sumy prądów na zamkniętej pętli torusa `Box240`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge

open SeedCore

/-- Kwadrat normy czynnika fazowego `L0_Seed.rot a` wynosi dokładnie `1` (`FourierStep.phase_norm`). -/
theorem rot_norm_sq_eq_one (a : ℝ) : ‖L0_Seed.rot a‖ ^ 2 = 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold L0_Seed.rot
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have ht := Real.cos_sq_add_sin_sq a
  linear_combination ht

/-- Anulowanie sprzężonej fazy `star (rot a) * rot a = 1` (`FourierStep.phase_cancel`). -/
theorem rot_star_mul_self (a : ℝ) : star (L0_Seed.rot a) * L0_Seed.rot a = 1 := by
  unfold L0_Seed.rot
  apply Complex.ext
  · simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.one_re]
    have ht := Real.cos_sq_add_sin_sq a
    linear_combination ht
  · simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.one_im]
    ring

/-- Nieujemność gęstości spinorowej `0 ≤ L0_Seed.normSq u` (`SpinDiversity.rho_nonneg`). -/
theorem seed_spin_density_nonneg (u : L0_Seed.SeedPair) : 0 ≤ L0_Seed.normSq u := by
  unfold L0_Seed.normSq
  positivity

/-- Antysymetryczny prąd prawdopodobieństwa na krawędzi `u → v` z transportem cechowania `U`. -/
def seedLinkCurrent (U : ℂ) (u v : L0_Seed.SeedPair) : ℝ :=
  (star u.1 * (U * v.1) + star u.2 * (U * v.2)).im

/-- **Antysymetria prądu krawędziowego (`TorusBalance.reverse_im`):**
odwrócenie krawędzi z jednoczesnym sprzężeniem łącznika `star U` zmienia znak prądu na przeciwny. -/
theorem seedLinkCurrent_reverse (U : ℂ) (u v : L0_Seed.SeedPair) :
    seedLinkCurrent (star U) v u = -seedLinkCurrent U u v := by
  unfold seedLinkCurrent
  have him : ∀ a b : ℂ, (star a * (star U * b)).im = -(star b * (U * a)).im := by
    intro a b
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [Complex.add_im, him]
  ring

/-- **Globalne prawo bilansu prądowego na kracie `Box240`:**
suma skierowanych prądów i prądów zwrotnych na wszystkich krawędziach `stepX` wynosi dokładnie `0`. -/
theorem box240_kirchhoff_current_zero_sum (ψ : L2_Memory240.Box240 → L0_Seed.SeedPair) :
    (∑ x : L2_Memory240.Box240,
      (seedLinkCurrent 1 (ψ x) (ψ (L2_Memory240.stepX x)) +
       seedLinkCurrent 1 (ψ (L2_Memory240.stepX x)) (ψ x))) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  have hrev := seedLinkCurrent_reverse 1 (ψ x) (ψ (L2_Memory240.stepX x))
  rw [star_one] at hrev
  rw [hrev]
  linarith

open SeedCore.Bridges.Hilbert_PauliQubit_Bridge
open SeedCore.Bridges.Condense_SEED04_ClockAndTurn_Bridge

def ketEquiv : (Fin 2 → ℂ) ≃ L0_Seed.SeedPair where
  toFun := ketToPair
  invFun := pairToKet
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def density (u : Fin 2 → ℂ) := Complex.normSq (u 0) + Complex.normSq (u 1)
def ketWedge (u v : Fin 2 → ℂ) := L0_Seed.canonicalWedge (ketToPair u) (ketToPair v)

theorem density_eq (u : Fin 2 → ℂ) : density u = L0_Seed.normSq (ketEquiv u) := by
  rw [density, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rfl

theorem density_nonnegative (u : Fin 2 → ℂ) : 0 ≤ density u := by
  rw [density_eq]
  exact seed_spin_density_nonneg _

def fourierPhase (a : ℝ) : ℂ := Complex.exp (a * Complex.I)
theorem fourierPhase_eq (a : ℝ) : fourierPhase a = L0_Seed.rot a := (rot_eq_exp a).symm

theorem phase_neg (a : ℝ) : fourierPhase (-a) = star (fourierPhase a) := by
  rw [fourierPhase_eq, fourierPhase_eq]
  simp only [L0_Seed.rot, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, star_add, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Periodic spatial grids of arbitrary positive side lengths, as in LineGauss. -/
abbrev Sites (n : Fin 3 → ℕ) := (i : Fin 3) → Fin (n i)
abbrev LinkArray (n : Fin 3 → ℕ) := Fin 3 → Sites n → ℝ
abbrev Phases (n : Fin 3 → ℕ) := Fin 3 → Sites n → ℂ
abbrev Field (n : Fin 3 → ℕ) := Sites n → Fin 2 → ℂ

variable {n : Fin 3 → ℕ}

def gridLink (q : ℝ) (A : LinkArray n) : Phases n := fun i x => fourierPhase (q * A i x)

theorem gridLink_unit (q : ℝ) (A : LinkArray n) (i : Fin 3) (x : Sites n) :
    star (gridLink q A i x) * gridLink q A i x = 1 := by
  rw [gridLink, fourierPhase_eq, rot_star_mul_self]

variable [∀ i, NeZero (n i)]

def before (i : Fin 3) (x : Sites n) : Sites n := Function.update x i (x i - 1)
def after (i : Fin 3) (x : Sites n) : Sites n := Function.update x i (x i + 1)

theorem before_comm (a b : Fin 3) (x : Sites n) :
    before b (before a x) = before a (before b x) := by
  by_cases h : a = b
  · rw [h]
  · unfold before
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h, Function.update_comm h]

def translation (a : Fin 3) : Sites n ≃ Sites n where
  toFun := after a
  invFun := before a
  left_inv x := by simp [before, after]
  right_inv x := by simp [before, after]

def diff (a : Fin 3) (f : Sites n → ℝ) (x : Sites n) := f x - f (before a x)

theorem diff_comm (a b : Fin 3) (f : Sites n → ℝ) :
    diff a (diff b f) = diff b (diff a f) := by
  funext x
  unfold diff
  rw [before_comm a b]
  ring

theorem diff_comm_point (a b : Fin 3) (f : Sites n → ℝ) (x : Sites n) :
    diff a (diff b f) x = diff b (diff a f) x := congrFun (diff_comm a b f) x

def divergence (E : LinkArray n) (x : Sites n) := ∑ a, diff a (E a) x

theorem divergence_sum (E : LinkArray n) : ∑ x, divergence E x = 0 := by
  unfold divergence
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [diff, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (translation (n := n) a).symm (E a)).symm

def flux (A : LinkArray n) (a b : Fin 3) (x : Sites n) :=
  A a x + A b (after a x) - A a (after b x) - A b x

theorem flux_skew (A : LinkArray n) (a b : Fin 3) (x : Sites n) :
    flux A a b x = -flux A b a x := by
  unfold flux
  ring

def coDiv (F : Fin 3 → LinkArray n) (a : Fin 3) (x : Sites n) :=
  ∑ b, diff b (F a b) x

def magnetic (A : LinkArray n) : LinkArray n := coDiv (flux A)

theorem divergence_coDiv (F : Fin 3 → LinkArray n)
    (h : ∀ a b x, F a b x = -F b a x) (x : Sites n) :
    divergence (coDiv F) x = 0 := by
  have expand : divergence (coDiv F) x = ∑ a, ∑ b, diff a (diff b (F a b)) x := by
    simp only [divergence, diff, coDiv, Finset.sum_sub_distrib]
  rw [expand]
  apply CharZero.eq_neg_self_iff.mp
  refine Finset.sum_comm.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [congrFun (diff_comm b a (F b a)) x]
  unfold diff
  simp only [h b a]
  ring

theorem divergence_magnetic (A : LinkArray n) (x : Sites n) :
    divergence (magnetic A) x = 0 := divergence_coDiv (flux A) (flux_skew A) x

def currentPart (κ : ℝ) (U : Phases n) (z : Field n) (k : Fin 2) : LinkArray n :=
  fun i x => 2 * κ * (star (z x k) * (star (U i x) * z (after i x) k)).im

def current (κ : ℝ) (U : Phases n) (z : Field n) : LinkArray n :=
  currentPart κ U z 0 + currentPart κ U z 1

theorem current_eq_seed (κ : ℝ) (U : Phases n) (z : Field n) (i : Fin 3) (x : Sites n) :
    current κ U z i x =
    2 * κ * seedLinkCurrent (star (U i x)) (ketEquiv (z x)) (ketEquiv (z (after i x))) := by
  simp only [current, currentPart, Pi.add_apply, seedLinkCurrent, Complex.add_im, mul_add]
  rfl

theorem current_total_divergence (κ : ℝ) (U : Phases n) (z : Field n) :
    ∑ x, divergence (current κ U z) x = 0 := divergence_sum _

end SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge

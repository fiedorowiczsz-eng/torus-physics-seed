import SeedCore.L4_DiracWilsonConservation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# B7.2. Konwencje na torusie v4

Używamy dokładnie działania β z bazy Weyla, zredukowanego do jednego spinora
Diraca. Iloczyn skalarny jest antyliniowy w pierwszym argumencie. B jest
rzeczywistym parametrem, D prędkością zmian potencjału na łączach. D nie
musi być stałe w przestrzeni.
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

abbrev WeylField (n : Fin 3 → ℕ) := Sites n → SeedPair

def betaD (Ψ : DiracField n) : DiracField n := fun x => ((Ψ x).2, (Ψ x).1)

def Chiral (s : ℝ) (Ψ : DiracField n) : Prop := betaD Ψ = (s : ℂ) • Ψ

def pack (s : ℝ) (u : WeylField n) : DiracField n := fun x => (u x, (s : ℂ) • u x)

def left (Ψ : DiracField n) : WeylField n := fun x => (Ψ x).1

def right (Ψ : DiracField n) : WeylField n := fun x => (Ψ x).2

def innerD (Φ Ψ : DiracField n) : ℂ := ∑ x, diracInner (Φ x) (Ψ x)

def normD2 (Ψ : DiracField n) : ℝ := ∑ x, diracDensity (Ψ x)

def path (A D : LinkArray n) (B : ℝ) : LinkArray n := A + B • D

theorem path_zero (A D : LinkArray n) : path A D 0 = A := by simp [path]

theorem path_hasDerivAt (A D : LinkArray n) (t : ℝ) : HasDerivAt (path A D) D t := by
  exact (((hasDerivAt_id' t).smul_const D).const_add A).congr_deriv (one_smul ℝ D)

theorem sign_sq {s : ℝ} (hs : s ^ 2 = 1) : (s : ℂ) * (s : ℂ) = 1 := by
  exact_mod_cast (show s * s = 1 by rw [← sq, hs])

theorem sign_ne {s : ℝ} (hs : s ^ 2 = 1) : s ≠ 0 := by
  rintro rfl
  norm_num at hs

theorem betaD_involutive (Ψ : DiracField n) : betaD (betaD Ψ) = Ψ := rfl

theorem chiral_pack {s : ℝ} (hs : s ^ 2 = 1) (u : WeylField n) : Chiral s (pack s u) := by
  funext x
  simp only [betaD, pack, Pi.smul_apply, Prod.smul_mk, smul_smul, sign_sq hs, one_smul]

theorem Chiral.right_eq {s : ℝ} {Ψ : DiracField n} (hc : Chiral s Ψ) :
    right Ψ = (s : ℂ) • left Ψ :=
  funext fun x => congrArg Prod.fst (congrFun hc x)

theorem Chiral.eq_pack {s : ℝ} {Ψ : DiracField n} (hc : Chiral s Ψ) :
    Ψ = pack s (left Ψ) := by
  funext x
  exact Prod.ext rfl (congrFun hc.right_eq x)

theorem pack_ne_zero_iff (s : ℝ) (u : WeylField n) : pack s u ≠ 0 ↔ u ≠ 0 := by
  constructor
  · intro hn h
    apply hn
    simp [h, pack, funext_iff]
  · intro hn h
    exact hn (funext fun x => congrArg Prod.fst (congrFun h x))

theorem innerD_add (Φ Ψ Ω : DiracField n) :
    innerD Φ (Ψ + Ω) = innerD Φ Ψ + innerD Φ Ω := by
  unfold innerD
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.add_apply, diracInner, Prod.fst_add, Prod.snd_add, pairInner_add_right]
  ring

theorem innerD_smul (c : ℂ) (Φ Ψ : DiracField n) :
    innerD Φ (c • Ψ) = c * innerD Φ Ψ := by
  unfold innerD
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right,
    mul_add]

theorem innerD_star (Φ Ψ : DiracField n) : star (innerD Φ Ψ) = innerD Ψ Φ := by
  simp only [innerD, diracInner, star_sum, star_add, pairInner_conj]

theorem innerD_smul_left (c : ℂ) (Φ Ψ : DiracField n) :
    innerD (c • Φ) Ψ = star c * innerD Φ Ψ := by
  rw [← innerD_star, innerD_smul, star_mul, innerD_star, mul_comm]

theorem innerD_beta (Φ Ψ : DiracField n) : innerD Φ (betaD Ψ) = innerD (betaD Φ) Ψ := by
  unfold innerD diracInner betaD
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem innerD_self (Ψ : DiracField n) : innerD Ψ Ψ = (normD2 Ψ : ℂ) := by
  simp only [innerD, diracInner_self, normD2, Complex.ofReal_sum]

theorem pair_norm_zero {u : SeedPair} (h : normSq u = 0) : u = 0 := by
  unfold normSq at h
  have ha := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp ha.1))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp ha.2))

theorem density_nonnegD (u : DiracSpinor) : 0 ≤ diracDensity u :=
  add_nonneg (seed_spin_density_nonneg _) (seed_spin_density_nonneg _)

theorem normD2_pos {Ψ : DiracField n} (hne : Ψ ≠ 0) : 0 < normD2 Ψ := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ => density_nonnegD (Ψ x)) ?_
  intro h
  apply hne
  funext x
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => density_nonnegD (Ψ y))).mp h.symm x (Finset.mem_univ _)
  have he := (add_eq_zero_iff_of_nonneg (seed_spin_density_nonneg _)
    (seed_spin_density_nonneg _)).mp hz
  exact Prod.ext (pair_norm_zero he.1) (pair_norm_zero he.2)

variable [∀ a, NeZero (n a)]

/-- Równanie własne na całej kracie, ze skalarem energii rzeczywistym.
Niezerowość jest oddzielną przesłanką tam, gdzie jest potrzebna. -/
def Eigen (m r q : ℝ) (A : LinkArray n) (E : ℝ) (Ψ : DiracField n) : Prop :=
  diracWilsonH m r q A Ψ = (E : ℂ) • Ψ

theorem hermitian (m r q : ℝ) (A : LinkArray n) (Φ Ψ : DiracField n) :
    innerD Φ (diracWilsonH m r q A Ψ) = innerD (diracWilsonH m r q A Φ) Ψ :=
  diracWilsonH_hermitian m r q A Φ Ψ

/-- Sam blok Wilsona, bez masy i kinetyki. -/
def wilsonPart (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) : DiracField n :=
  fun x => (((r / 2 : ℝ) : ℂ) • wilsonLap q A (right Ψ) x,
            ((r / 2 : ℝ) : ℂ) • wilsonLap q A (left Ψ) x)

theorem diracWilsonH_split (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) :
    diracWilsonH m r q A Ψ = diracH m q A Ψ + wilsonPart r q A Ψ := by
  funext x
  apply Prod.ext <;> simp only [diracWilsonH, diracH, wilsonPart, massWilsonOp,
    Pi.add_apply, Prod.fst_add, Prod.snd_add, add_assoc] <;> rfl

/-- Pochodna łącza U w kierunku D. Na łączu do przodu SEED używa U*. -/
def dLink (q : ℝ) (A D : LinkArray n) (a : Fin 3) (x : Sites n) : ℂ :=
  ((q * D a x : ℝ) : ℂ) * Complex.I * gridLink q A a x

/-- Pełna pochodna laplasjanu. Każde łącze wsteczne bierze D w swoim początku. -/
def dLap (q : ℝ) (A D : LinkArray n) (u : WeylField n) : WeylField n :=
  fun x => ∑ a : Fin 3,
    (-(star (dLink q A D a x) • u (after a x)) -
      dLink q A D a (before a x) • u (before a x))

def dWilson (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) : DiracField n :=
  fun x => (((r / 2 : ℝ) : ℂ) • dLap q A D (right Ψ) x,
            ((r / 2 : ℝ) : ℂ) • dLap q A D (left Ψ) x)

def dCov (q : ℝ) (A D : LinkArray n) (a : Fin 3) (u : WeylField n) (x : Sites n) : SeedPair :=
  (2 : ℂ)⁻¹ • (star (dLink q A D a x) • u (after a x) -
    dLink q A D a (before a x) • u (before a x))

def dWeyl (s q : ℝ) (A D : LinkArray n) (u : WeylField n) : WeylField n :=
  fun x => ∑ a : Fin 3, (-(s : ℂ) * Complex.I) • pauli a (dCov q A D a u x)

def dKinetic (q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) : DiracField n :=
  fun x => (dWeyl 1 q A D (left Ψ) x, dWeyl (-1) q A D (right Ψ) x)

def dH (r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) : DiracField n :=
  dKinetic q A D Ψ + dWilson r q A D Ψ

/-- Skalar orbitalny bez znaku β, ładunku i parametru Wilsona. -/
def orbital (q : ℝ) (A : LinkArray n) (Ψ : DiracField n) : LinkArray n :=
  fun a x => (star (gridLink q A a x) * diracInner (Ψ x) (Ψ (after a x))).im

omit [∀ a, NeZero (n a)] in
/-- Skończone parowanie potencjału z prądem. -/
def linkSum (D J : LinkArray n) : ℝ := ∑ a, ∑ x, D a x * J a x

/-- Wkład ze znakiem w konwencji SEED. Dla stanu o normie jeden
i gałęzi własnej jest równy pochodnej energii. -/
def shift (s r q : ℝ) (A D : LinkArray n) (Ψ : DiracField n) : ℝ :=
  -(s * r * q) * linkSum D (orbital q A Ψ)

end SeedCore.V5.B7Wilson

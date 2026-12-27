import SeedCore.V5.Optics.B5ShapiroAxis
import SeedCore.V5.Optics.B5ShapiroSymbol

/-!
Superpozycja dokładnych rozwiązań i obie kwadratury fali biegnącej.
Wszystkie stany kroku są rzeczywiste, również przy użyciu dwóch profili.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem curl_add (np : PlaqWeight n) (A B : LinkArray n) :
    opticalCurlB np (A + B) = opticalCurlB np A + opticalCurlB np B := by
  funext a x
  simp only [opticalCurlB, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [flux, Pi.add_apply]
  ring

theorem yee_add (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (u v : LinkArray n × LinkArray n) :
    opticalYeeStep dt ne np (u + v) = opticalYeeStep dt ne np u + opticalYeeStep dt ne np v := by
  let half (s : LinkArray n × LinkArray n) : LinkArray n := fun a x => s.1 a x - dt / 2 * s.2 a x
  have hh : half (u + v) = half u + half v := by
    funext a x
    simp only [half, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  have hk := congrArg (opticalCurlB np) hh
  rw [curl_add] at hk
  unfold half at hk
  apply Prod.ext <;> funext a x <;> unfold opticalYeeStep <;>
    dsimp only <;> rw [hk] <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring

/-- Rozwiązanie dla dowolnej fazy. Amplituda drugiej składowej zawiera
czynnik wynikający z dwóch półkroków potencjału. -/
def oscillation (dt w φ : ℝ) (P : LinkArray n) : LinkArray n × LinkArray n :=
  (fun a x => cos φ * P a x, fun a x => w / clockCos dt w * sin φ * P a x)

theorem oscillation_step {dt w : ℝ} {ne : LinkArray n} {np : PlaqWeight n}
    (P : LinkArray n) (he : ∀ a x, (ne a x)⁻¹ * opticalCurlB np P a x = w ^ 2 * P a x)
    (ht : |dt * w / 2| < 1) (φ : ℝ) :
    opticalYeeStep dt ne np (oscillation dt w φ P) =
      oscillation dt w (φ + angle dt w) P :=
  opticalYeeStep_eigenmode_one_step dt w (angle dt w) φ ne np P he (angle_dispersion ht.le)
    (clockCos_pos ht).ne'

/-- Dwie kwadratury z przesunięciem fazowym o ćwierć okresu.
`P = cos(kx), Q = sin(kx)` dają `cos(φ - kx)`. -/
def quadrature (dt w φ : ℝ) (P Q : LinkArray n) : LinkArray n × LinkArray n :=
  oscillation dt w φ P + oscillation dt w (φ - π / 2) Q

theorem quadrature_iter {dt w : ℝ} {ne : LinkArray n} {np : PlaqWeight n}
    (P Q : LinkArray n)
    (hp : ∀ a x, (ne a x)⁻¹ * opticalCurlB np P a x = w ^ 2 * P a x)
    (hq : ∀ a x, (ne a x)⁻¹ * opticalCurlB np Q a x = w ^ 2 * Q a x)
    (ht : |dt * w / 2| < 1) (φ : ℝ) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] (quadrature dt w φ P Q) =
      quadrature dt w (φ + j * angle dt w) P Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, quadrature, yee_add,
      oscillation_step P hp ht, oscillation_step Q hq ht, quadrature]
    push_cast
    ring_nf

variable {d b : Fin 3} {e p : Row (n d)} {ne : LinkArray n} {np : PlaqWeight n}

theorem lift_eigen (h : d ≠ b) (hs : Stratified d b e p ne np) {w : ℝ}
    (f : Row (n d)) (heig : ∀ i, rowForce e p f i = w ^ 2 * f i) (a : Fin 3) (x : Sites n) :
    (ne a x)⁻¹ * opticalCurlB np (liftField d b f) a x = w ^ 2 * liftField d b f a x := by
  have hf := congrFun (congrFun (liftField_force h hs f) a) x
  rw [hf]
  by_cases ha : a = b <;> simp [liftField, ha, heig]

/-- Twierdzenie użyte także dla wspólnych modów warstw. -/
theorem row_quadrature_iter (h : d ≠ b) (hs : Stratified d b e p ne np) {dt w : ℝ}
    (f g : Row (n d)) (hf : ∀ i, rowForce e p f i = w ^ 2 * f i)
    (hg : ∀ i, rowForce e p g i = w ^ 2 * g i)
    (ht : |dt * w / 2| < 1) (φ : ℝ) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] (quadrature dt w φ (liftField d b f) (liftField d b g)) =
      quadrature dt w (φ + j * angle dt w) (liftField d b f) (liftField d b g) :=
  quadrature_iter _ _ (lift_eigen h hs f hf) (lift_eigen h hs g hg) ht φ j

/-- Dokładne dodawanie stanów po dowolnej liczbie kroków. -/
theorem yee_iter_add (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (u v : LinkArray n × LinkArray n) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] (u + v) =
      (opticalYeeStep dt ne np)^[j] u + (opticalYeeStep dt ne np)^[j] v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply', ih, yee_add]

theorem yee_iter_zero (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] 0 = 0 := by
  have hz := yee_iter_add dt ne np 0 0 j
  rw [zero_add] at hz
  exact add_left_cancel (hz.symm.trans (add_zero _).symm)

/-- Pakiet skończony. Można mieszać kierunki, polaryzacje i częstości. -/
theorem yee_iter_sum {ι : Type*} (I : Finset ι) (dt : ℝ) (ne : LinkArray n)
    (np : PlaqWeight n) (s : ι → LinkArray n × LinkArray n) (j : ℕ) :
    (opticalYeeStep dt ne np)^[j] (∑ i ∈ I, s i) =
      ∑ i ∈ I, (opticalYeeStep dt ne np)^[j] (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [yee_iter_zero]
  | @insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, yee_iter_add, ih]

end SeedCore.V5.B5Shapiro

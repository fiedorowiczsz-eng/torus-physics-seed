import SeedCore.L4_DiracWilsonConservation

/-!
# Strumień rzeczywisty i sprzężenie na kracie

Sumy po wszystkich uporządkowanych parach kierunków liczą każdą
niezdegenerowaną płaszczyznę dwukrotnie. To ustala współczynnik 1/4 w energii.
Rachunek nie wymaga rozłączności czterech boków plakietki.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation

variable {n : Fin 3 → ℕ}

/-- Wartości na wszystkich zorientowanych plakietkach, także na przekątnej. -/
abbrev Faces (n : Fin 3 → ℕ) := Fin 3 → LinkArray n

def faceSum (F : Faces n) : ℝ := ∑ a, ∑ b, ∑ x, F a b x

def linkPair (A B : LinkArray n) : ℝ := ∑ a, ∑ x, A a x * B a x

theorem faceSum_nonneg {F : Faces n} (h : ∀ a b x, 0 ≤ F a b x) : 0 ≤ faceSum F :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun x _ => h a b x

theorem faceSum_zero_iff {F : Faces n} (h : ∀ a b x, 0 ≤ F a b x) :
    faceSum F = 0 ↔ ∀ a b x, F a b x = 0 := by
  constructor
  · intro hz a b x
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ => h i j y)).mp hz a
        (Finset.mem_univ _)
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun y _ => h a j y)).mp ha b (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h a b y)).mp hb x (Finset.mem_univ _)
  · intro hz
    simp [faceSum, hz]

theorem faceSum_sub (F G : Faces n) :
    faceSum (fun a b x => F a b x - G a b x) = faceSum F - faceSum G := by
  simp only [faceSum, Finset.sum_sub_distrib]

theorem faceSum_swap (F : Faces n) :
    faceSum (fun a b x => F b a x) = faceSum F := Finset.sum_comm

theorem linkPair_self_eq_zero (V : LinkArray n) : linkPair V V = 0 ↔ V = 0 := by
  constructor
  · intro hz
    funext a x
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Finset.sum_nonneg fun y _ => mul_self_nonneg (V b y))).mp hz a (Finset.mem_univ a)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_self_nonneg (V a y))).mp ha x (Finset.mem_univ x))
  · rintro rfl
    simp [linkPair]

theorem linkPair_separates {V W : LinkArray n}
    (h : ∀ D, linkPair D V = linkPair D W) : V = W := by
  apply sub_eq_zero.mp
  apply (linkPair_self_eq_zero _).mp
  have he (D : LinkArray n) : linkPair D (V - W) = linkPair D V - linkPair D W := by
    simp only [linkPair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [he, h, sub_self]

variable [∀ a, NeZero (n a)]

/-- Przesunięcie sumy po wierzchołkach. -/
theorem sum_diff_by_parts (b : Fin 3) (f g : Sites n → ℝ) :
    (∑ x, f x * diff b g x) = ∑ x, (f x - f (after b x)) * g x := by
  have he : (∑ x, f x * g (before b x)) = ∑ x, f (after b x) * g x := by
    rw [← Equiv.sum_comp (translation (n := n) b)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change f (after b x) * g (before b (after b x)) = _
    rw [before_after]
  simp only [diff, mul_sub, sub_mul, Finset.sum_sub_distrib, he]

/-- Całkowanie przez części obejmuje też nieliniowe, niekoniecznie dokładne 2-formy. -/
theorem coDiv_pair (D : LinkArray n) (F : Faces n)
    (hF : ∀ a b x, F a b x = -F b a x) :
    2 * linkPair D (coDiv F) = faceSum (fun a b x => flux D a b x * F a b x) := by
  let G : Faces n := fun a b x => (D a x - D a (after b x)) * F a b x
  have h : linkPair D (coDiv F) = faceSum G := by
    unfold linkPair faceSum coDiv
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => sum_diff_by_parts b (D a) (F a b)
  rw [two_mul, h]
  calc
    faceSum G + faceSum G = faceSum G + faceSum (fun a b x => G b a x) := by
      rw [faceSum_swap]
    _ = _ := by
      simp only [faceSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [G, flux]
      rw [hF b a x]
      ring

theorem flux_sub (A B : LinkArray n) :
    flux (A - B) = flux A - flux B := by
  funext a b x
  simp only [flux, Pi.sub_apply]
  ring

theorem magnetic_sub (A B : LinkArray n) :
    magnetic (A - B) = magnetic A - magnetic B := by
  funext a x
  simp only [magnetic, flux_sub, coDiv, diff, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

/-- Nie ma ukrytego jądra kodywergencji na rzeczywistych strumieniach dokładnych. -/
theorem magnetic_eq_zero_iff (A : LinkArray n) : magnetic A = 0 ↔ flux A = 0 := by
  constructor
  · intro h
    have hz := coDiv_pair A (flux A) (flux_skew A)
    rw [← magnetic, h] at hz
    have he : faceSum (fun a b x => flux A a b x * flux A a b x) = 0 := by
      rw [← hz]
      simp [linkPair]
    funext a b x
    exact mul_self_eq_zero.mp ((faceSum_zero_iff
      (fun i j y => mul_self_nonneg (flux A i j y))).mp he a b x)
  · intro h
    simp [magnetic, h, coDiv, diff, funext_iff]

/-- Dwa rzeczywiste podniesienia wyznaczają tę samą siłę wtedy i tylko wtedy,
gdy mają identyczne strumienie, przed redukcją modulo pełny obrót. -/
theorem magnetic_eq_iff (A B : LinkArray n) :
    magnetic A = magnetic B ↔ flux A = flux B := by
  rw [← sub_eq_zero, ← magnetic_sub, magnetic_eq_zero_iff, flux_sub, sub_eq_zero]

/-- Energia L4 bez wybierania jednej z dwóch orientacji płaszczyzny. -/
theorem emEnergy_faces (A E : LinkArray n) :
    emEnergy A E = linkPair E E / 2 + faceSum (fun a b x => flux A a b x ^ 2) / 4 := by
  have h := coDiv_pair A (flux A) (flux_skew A)
  rw [← magnetic, linkPair, magnetic_variation_identity] at h
  simp only [← sq] at h
  simp only [emEnergy, linkPair, ← sq]
  linarith

theorem magnetic_energy_zero_iff (A : LinkArray n) :
    emEnergy A 0 = 0 ↔ flux A = 0 := by
  rw [emEnergy_faces]
  simp only [linkPair, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_div, zero_add,
    div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
  rw [faceSum_zero_iff (fun a b x => sq_nonneg (flux A a b x))]
  simp only [sq_eq_zero_iff, funext_iff, Pi.zero_apply]

end SeedCore.V5.B1Restrict

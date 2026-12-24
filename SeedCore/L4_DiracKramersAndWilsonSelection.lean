import SeedCore.L4_DiracWilsonMaxwell
import SeedCore.L4_ClockDiracWilson

/-!
# Symetria Kramersa i warunkowa selekcja członu Wilsona

`Kramers.TR` przenosi spinor na sprzężone łącza. Gdy sprzężenie zachowuje
łącza, `Kramers.degenerate` daje partnera o tej samej energii w tym samym tle.

W klasie rzeczywistych symboli skalarnych najbliższych sąsiadów parzystość,
zanik w zerze i zgodność wartości na końcach osi dają postać `r W`
z jednoznacznym `r` dla zadanego symbolu.
`wilsonLap` jest jedynym gradientem połowy kosztu łączy względem rzeczywistego
iloczynu skalarnego `Wariacja.B`. Wybór poprawki `(r/2) • chiralSwap`
i wymóg braku dodatkowych zer dla **wszystkich** `m ≥ 0` to dodatkowe warunki.
Drugi warunek ustala znak `r > 0`. Samo Ziarno `Q, Ω` nie ustala tu znaku
ani wartości `r`, a przy `m = 0` dyspersja jest parzysta względem `r`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L4_DiracKramersAndWilsonSelection

/-! ## Symetria antyliniowa na torusie i para Kramersa -/

namespace Kramers

open SeedCore.L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedAlternatives

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def T (ψ : DiracSpinor) : DiracSpinor := (kramersAntipode ψ.1, kramersAntipode ψ.2)

theorem twice (ψ : DiracSpinor) : T (T ψ) = -ψ := by apply Prod.ext <;> simp [T,kramers_twice]

theorem orthogonal (ψ : DiracSpinor) : diracInner ψ (T ψ) = 0 := by
  simp only [diracInner,T,pairInner,kramersAntipode]
  ring

theorem kSum (g : Fin 3 → SeedPair) :
    kramersAntipode (∑ a, g a) = ∑ a, kramersAntipode (g a) := by
  simp only [Fin.sum_univ_three,kramers_add]

/-- Sprzężenie łączy przenosi równanie na drugie tło przy tych samych `m` i `r`. -/
theorem TR (m r q q' : ℝ) (A A' : LinkArray n)
    (hu : ∀ a x, gridLink q' A' a x = star (gridLink q A a x))
    (Ψ : DiracField n) (x : Sites n) :
    diracWilsonH m r q' A' (fun y => T (Ψ y)) x = T (diracWilsonH m r q A Ψ x) := by
  have hd (a : Fin 3) (ψ : Sites n → SeedPair) :
      covDiff q' A' a (fun y => kramersAntipode (ψ y)) x = kramersAntipode (covDiff q A a ψ x) := by
    unfold covDiff
    rw [kramers_smul,kramers_sub,kramers_smul,kramers_smul,hu,hu,
      show star ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ by simp]
  have hw (s : ℝ) (ψ : Sites n → SeedPair) :
      weylKin s q' A' (fun y => kramersAntipode (ψ y)) x = kramersAntipode (weylKin s q A ψ x) := by
    unfold weylKin
    rw [kSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hd,pauli_kramers,kramers_smul,smul_neg,← neg_smul]
    simp
  have hl (ψ : Sites n → SeedPair) :
      wilsonLap q' A' (fun y => kramersAntipode (ψ y)) x = kramersAntipode (wilsonLap q A ψ x) := by
    unfold wilsonLap
    rw [kSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [kramers_sub,kramers_sub,kramers_smul,kramers_smul,kramers_smul,hu,hu,
      show star (2:ℂ) = (2:ℂ) by simp]
  apply Prod.ext <;> simp only [diracWilsonH,T,massWilsonOp,hw,hl,kramers_add,kramers_smul] <;> simp

/-- Dla łączy równych swym sprzężeniom i rzeczywistego `E` istnieje niezerowy partner
ortogonalny punktowo, o tej samej gęstości i tej samej wartości własnej. -/
theorem degenerate (m r q E : ℝ) (A : LinkArray n)
    (hu : ∀ a x, gridLink q A a x = star (gridLink q A a x))
    (Ψ : DiracField n) (hn : Ψ ≠ 0)
    (he : ∀ x, diracWilsonH m r q A Ψ x = (E : ℂ) • Ψ x) :
    ∃ Φ : DiracField n, Φ ≠ 0 ∧ (∀ x, diracInner (Ψ x) (Φ x) = 0) ∧
      (∀ x, diracDensity (Φ x) = diracDensity (Ψ x)) ∧
      (∀ x, diracWilsonH m r q A Φ x = (E : ℂ) • Φ x) := by
  refine ⟨fun y => T (Ψ y),?_,fun x => orthogonal (Ψ x),?_,?_⟩
  · intro h
    apply hn
    funext x
    have hh := twice (Ψ x)
    have h0 : T (Ψ x) = 0 := congrFun h x
    rw [h0,show T 0 = 0 by simp [T,kramersAntipode]] at hh
    exact neg_eq_zero.mp hh.symm
  · intro x
    simp [diracDensity,T,kramers_normSq]
  · intro x
    rw [TR m r q q A A hu,he]
    apply Prod.ext <;> simp only [T,Prod.smul_fst,Prod.smul_snd,kramers_smul,show star (E:ℂ) = E by simp]

omit [∀ a, NeZero (n a)] in
theorem free (q : ℝ) (a : Fin 3) (x : Sites n) :
    gridLink q 0 a x = star (gridLink q 0 a x) := by
  simp [gridLink, fourierPhase_eq,rot]

end Kramers

/-! ## Postać symbolu, warunek braku dodatkowych zer i test kosztu -/

namespace Wilson

open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_ClockDiracWilson
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge

abbrev Mom := Fin 3 → ℝ
def axis (i : Fin 3) (t : ℝ) : Mom := fun j => if j = i then t else 0
def nearest (c : ℝ) (a b p : Mom) : ℝ :=
  c + ∑ j : Fin 3, (a j * Real.cos (p j) + b j * Real.sin (p j))
def W (p : Mom) : ℝ := ∑ j : Fin 3, (1 - Real.cos (p j))

theorem axisFormula (c : ℝ) (a b : Mom) (i : Fin 3) (t : ℝ) :
    nearest c a b (axis i t) =
      nearest c a b 0 + (a i * (Real.cos t - 1) + b i * Real.sin t) := by
  have he (j : Fin 3) :
      a j * Real.cos (axis i t j) + b j * Real.sin (axis i t j) =
        a j + (if j = i then a i * (Real.cos t - 1) + b i * Real.sin t else 0) := by
    by_cases h : j = i
    · simp [axis,h]; ring
    · simp [axis,h]
  simp only [nearest,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Pi.zero_apply,Real.cos_zero,Real.sin_zero,mul_one,mul_zero,add_zero]
  ring

theorem axisW (i : Fin 3) : W (axis i Real.pi) = 2 := by
  have h (j : Fin 3) : 1 - Real.cos (axis i Real.pi j) = if j = i then 2 else 0 := by
    by_cases he : j = i <;> simp [axis,he]; norm_num
  simp [W,h]

/-- W klasie `nearest` symetrie ustalają postać symbolu z jednym rzeczywistym parametrem. -/
theorem classify (c : ℝ) (a b : Mom)
    (hz : nearest c a b 0 = 0)
    (he : ∀ p : Mom, nearest c a b (-p) = nearest c a b p)
    (hi : ∀ i j : Fin 3, nearest c a b (axis i Real.pi) = nearest c a b (axis j Real.pi)) :
    ∃! r : ℝ, ∀ p, nearest c a b p = r * W p := by
  have hb (i : Fin 3) : b i = 0 := by
    have hh := he (axis i (Real.pi/2))
    have hneg : -axis i (Real.pi/2) = axis i (-(Real.pi/2)) := by
      funext j
      by_cases hj : j = i <;> simp [axis,hj]
    rw [hneg,axisFormula,axisFormula] at hh
    simp only [Real.cos_neg,Real.sin_neg,Real.sin_pi_div_two] at hh
    linarith
  have ha (i : Fin 3) : a i = a 0 := by
    have hh := hi i 0
    rw [axisFormula,axisFormula,Real.cos_pi,Real.sin_pi] at hh
    linarith
  have hzero : c + ∑ _i : Fin 3, a 0 = 0 := by
    simpa [nearest,ha] using hz
  have eq (p : Mom) : nearest c a b p = -a 0 * W p := by
    simp only [nearest,hb,ha,zero_mul,add_zero,W,Finset.mul_sum]
    rw [show c = -(∑ _i : Fin 3, a 0) by linarith, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨-a 0,eq,?_⟩
  intro r hr
  have hh := (hr (axis 0 Real.pi)).symm.trans (eq (axis 0 Real.pi))
  rw [axisW] at hh
  linarith

def NoExtra (r : ℝ) : Prop :=
  ∀ m : ℝ, 0 ≤ m → ∀ p : Mom, diracWilsonDispersionSq m r p = 0 ↔
    m = 0 ∧ ∀ i : Fin 3, Real.cos (p i) = 1

/-- Warunkowa selekcja znaku. Przy `r ≤ 0` masa `-2r` daje dodatkowe zero na końcu osi. -/
theorem sign (r : ℝ) : NoExtra r ↔ 0 < r := by
  constructor
  · intro h
    by_contra! hr
    have hz : diracWilsonDispersionSq (-2*r) r (axis 0 Real.pi) = 0 := by
      have hw : (∑ i : Fin 3, (1 - Real.cos (axis 0 Real.pi i))) = 2 := axisW 0
      rw [diracWilsonDispersionSq, wilsonEffMass, hw]
      have hs (i : Fin 3) : Real.sin (axis 0 Real.pi i) = 0 := by
        by_cases h0 : i = 0 <;> simp [axis,h0]
      simp only [hs,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero]
      ring
    have contra := ((h (-2*r) (by linarith) _).mp hz).2 0
    norm_num [axis] at contra
  · exact fun hr _ hm p => wilson_eliminates_all_doublers hm hr p

theorem massless_sign_blind (r : ℝ) (p : Mom) :
    diracWilsonDispersionSq 0 (-r) p = diracWilsonDispersionSq 0 r p := by
  unfold diracWilsonDispersionSq wilsonEffMass
  ring

/-- Równoważność wymaga ściśle dodatniej sumy kosztów obu składowych. -/
theorem measured_cost {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
    (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n)
    (h : 0 < wilsonLinkCost q A (fun y => (Ψ y).1) + wilsonLinkCost q A (fun y => (Ψ y).2)) :
    0 < (∑ x : Sites n, diracInner (chiralSwap (Ψ x))
      (diracWilsonH m r q A Ψ x - diracH m q A Ψ x)).re ↔ NoExtra r := by
  rw [diracWilsonH_scalar_wilson_part_eq_linkCost,Complex.ofReal_re,sign,
    mul_pos_iff_of_pos_right h]
  constructor <;> intro H <;> linarith

end Wilson

/-! ## Pierwsza wariacja połowy kosztu łączy i jednoznaczność gradientu -/

namespace Wariacja

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell SeedCore.L4_ClockDiracWilson

abbrev V (n : Fin 3 → ℕ) := Sites n → SeedPair
variable {n : Fin 3 → ℕ}

def shift (ψ η : V n) (t : ℝ) : V n := fun x => ψ x + (t:ℂ) • η x
def B (η ψ : V n) := (∑ x : Sites n, pairInner (η x) (ψ x)).re

theorem symmetry (η ψ : V n) : B η ψ = B ψ η := by
  unfold B
  rw [Complex.re_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← pairInner_conj]
  simp

theorem shift_right (φ ψ η : V n) (t : ℝ) :
    B φ (shift ψ η t) = B φ ψ + t * B φ η := by
  unfold B shift
  simp only [pairInner_add_right,pairInner_smul_right,Finset.sum_add_distrib,
    ← Finset.mul_sum,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem sub_right (φ ψ η : V n) : B φ (ψ - η) = B φ ψ - B φ η := by
  unfold B
  simp only [Pi.sub_apply,pairInner_sub_right,Finset.sum_sub_distrib,Complex.sub_re]

theorem separate (φ ψ : V n) (h : ∀ η, B η φ = B η ψ) : φ = ψ := by
  have he : B (φ-ψ) (φ-ψ) = 0 := by rw [sub_right,h (φ-ψ),sub_self]
  simp only [B, pairInner_self, Complex.re_sum, Complex.ofReal_re] at he
  have hn : ∀ x ∈ (Finset.univ : Finset (Sites n)), 0 ≤ normSq ((φ-ψ) x) :=
    fun x _ => by unfold normSq; positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp he
  apply sub_eq_zero.mp
  funext x
  have hc := hz x (Finset.mem_univ _)
  unfold normSq at hc
  apply Prod.ext
  · exact norm_eq_zero.mp (show ‖((φ-ψ) x).1‖ = 0 by nlinarith [sq_nonneg ‖((φ-ψ) x).2‖])
  · exact norm_eq_zero.mp (show ‖((φ-ψ) x).2‖ = 0 by nlinarith [sq_nonneg ‖((φ-ψ) x).1‖])

variable [∀ a, NeZero (n a)]

theorem lin (q : ℝ) (A : LinkArray n) (ψ η : V n) (t : ℝ) :
    wilsonLap q A (shift ψ η t) = shift (wilsonLap q A ψ) (wilsonLap q A η) t := by
  funext x
  unfold shift wilsonLap
  rw [Finset.smul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  module

theorem symmetric (q : ℝ) (A : LinkArray n) (ψ η : V n) :
    B ψ (wilsonLap q A η) = B η (wilsonLap q A ψ) := by
  rw [symmetry η]
  exact congrArg Complex.re (wilsonLap_hermitian q A ψ η)

theorem identity (q : ℝ) (A : LinkArray n) (ψ η : V n) (t : ℝ) :
    wilsonLinkCost q A (shift ψ η t) =
       wilsonLinkCost q A ψ + 2*t*B η (wilsonLap q A ψ) + t^2*wilsonLinkCost q A η := by
  have aux (v : V n) : wilsonLinkCost q A v = B v (wilsonLap q A v) :=
    (wilsonLap_energy_re q A v).symm
  rw [aux,lin,shift_right,symmetry,shift_right,symmetry (shift ψ η t),shift_right,
      aux,aux,symmetry (wilsonLap q A ψ),symmetry (wilsonLap q A ψ),
      symmetry (wilsonLap q A η),symmetry (wilsonLap q A η), symmetric q A ψ η]
  ring

def Grad (q : ℝ) (A : LinkArray n) (ψ p : V n) : Prop :=
  ∀ η, HasDerivAt (fun t => wilsonLinkCost q A (shift ψ η t) / 2) (B η p) 0

theorem gradient (q : ℝ) (A : LinkArray n) (ψ : V n) : Grad q A ψ (wilsonLap q A ψ) := by
  intro η
  simp only [identity]
  have h := ((((hasDerivAt_const (0:ℝ) (wilsonLinkCost q A ψ)).add
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (B η (wilsonLap q A ψ)))).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (wilsonLinkCost q A η))).div_const 2)
  exact h.congr_deriv (by norm_num)

/-- Wszystkie rzeczywiste pochodne kierunkowe wyznaczają gradient połowy kosztu. -/
theorem unique_gradient (q : ℝ) (A : LinkArray n) (ψ p : V n) :
    Grad q A ψ p ↔ p = wilsonLap q A ψ := by
  constructor
  · intro h
    exact separate p _ (fun η => (h η).unique (gradient q A ψ η))
  · rintro rfl
    exact gradient _ _ _

/-- Po wyborze zamiany chiralności i współczynnika `r/2` otrzymujemy operator kratowy. -/
theorem corrected_operator (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n)
    (L R : V n) (hl : Grad q A (fun x => (Ψ x).1) L)
    (hr : Grad q A (fun x => (Ψ x).2) R) (x : Sites n) :
    diracH m q A Ψ x + ((r/2 : ℝ):ℂ) • chiralSwap (L x, R x) = diracWilsonH m r q A Ψ x := by
  rw [(unique_gradient _ _ _ _).mp hl, (unique_gradient _ _ _ _).mp hr]
  apply Prod.ext <;> simp only [diracH,diracWilsonH,massWilsonOp,chiralSwap,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,add_assoc]

end Wariacja

/-! ## Kontrola aksjomatów -/

#print axioms Kramers.twice
#print axioms Kramers.orthogonal
#print axioms Kramers.kSum
#print axioms Kramers.TR
#print axioms Kramers.degenerate
#print axioms Kramers.free
#print axioms Wilson.axisFormula
#print axioms Wilson.axisW
#print axioms Wilson.classify
#print axioms Wilson.sign
#print axioms Wilson.massless_sign_blind
#print axioms Wilson.measured_cost
#print axioms Wariacja.symmetry
#print axioms Wariacja.shift_right
#print axioms Wariacja.sub_right
#print axioms Wariacja.separate
#print axioms Wariacja.lin
#print axioms Wariacja.symmetric
#print axioms Wariacja.identity
#print axioms Wariacja.gradient
#print axioms Wariacja.unique_gradient
#print axioms Wariacja.corrected_operator

end SeedCore.L4_DiracKramersAndWilsonSelection

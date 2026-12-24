import SeedCore.L0_SU2Characterization
import SeedCore.L5_BPSIntegralAndRNAsymptotics
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Warunkowa selekcja potencjału Higgsa i skala Derricka–Skyrme’a

Niezmienniczość względem SU(2) daje zależność od `N = normSq u`. Zakładamy
stopień co najwyżej 4 na osi `pole t`, a następnie ścisłe minimum radialne
przy `N₀ > 0` na półosi `N ≥ 0`. Wtedy `V - V_min = a (N - N₀)²` i `a > 0`.
Ograniczenie stopnia i wartości parametrów `a, N₀` nie wynikają tu z `Q, Ω`.
Potencjał w dublecie ma wtedy stopień 4. Po podstawieniu kwadratowej
mapy `blochHiggs u` do potencjału czwartego stopnia w reprezentacji
dołączonej otrzymujemy
`(λ/4) (N² - v²)²`, czyli dla `λ ≠ 0` wielomian stopnia 8 w pierwotnym dublecie.

Dla `E₂, E₄ > 0` i `E₀ ≥ 0` minimalizujemy energię wyłącznie w rodzinie
skal `R > 0`. Bramka `PhysicalSolitonLocalizationGate` pozostaje otwarta.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L5_HiggsSelectionAndDerrickScale

/-! ## Niezmienniczość, wielomian na osi i minimum radialne -/

namespace Higgs

open SeedCore.L0_Abstract (su2Step hermNormSq complex_hermNormSq_eq su2_preserves_hermNormSq)
open SeedCore.L0_Seed (SeedPair normSq)
open SeedCore.L5_BPSIntegralAndRNAsymptotics (blochHiggs_trace_sq_re)
open SeedCore.L5_BlochHiggsJackiwRebbi (blochHiggs)
open Filter Topology

def Invariant (V : SeedPair → ℝ) : Prop :=
  ∀ a b : ℂ, a * star a + b * star b = 1 → ∀ u, V (su2Step a b u) = V u

def pole (v : ℝ) : SeedPair := (0,(v:ℂ))

theorem rotate (u : SeedPair) (v : ℝ) (hv : 0 < v) (hu : normSq u = v^2) :
    ∃ a b : ℂ, a * star a + b * star b = 1 ∧ su2Step a b u = pole v := by
  have hn : u.1*star u.1 + u.2*star u.2 = (v : ℂ)^2 := by
    change hermNormSq u = _
    rw [complex_hermNormSq_eq,hu,Complex.ofReal_pow]
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  refine ⟨u.2/v, star u.1/v, ?_, ?_⟩
  · simp only [Complex.star_def, map_div₀, Complex.conj_ofReal, Complex.conj_conj] at hn ⊢
    field_simp
    linear_combination hn
  · apply Prod.ext
    · simp [su2Step,SeedCore.L0_Abstract.linearStep,pole]
      field_simp
      ring
    · simp only [su2Step,SeedCore.L0_Abstract.linearStep,pole, Complex.star_def,
        map_div₀,Complex.conj_ofReal] at hn ⊢
      field_simp
      linear_combination hn

theorem radial (V : SeedPair → ℝ) :
    Invariant V ↔ ∃ f : ℝ → ℝ, ∀ u, V u = f (normSq u) := by
  constructor
  · intro h
    refine ⟨fun s => V (pole (Real.sqrt s)),fun u => ?_⟩
    have hn : 0 ≤ normSq u := by unfold normSq; positivity
    rcases hn.eq_or_lt with h0 | hp
    · have h1 : ‖u.1‖ = 0 := by unfold normSq at h0; nlinarith [sq_nonneg ‖u.2‖]
      have h2 : ‖u.2‖ = 0 := by unfold normSq at h0; nlinarith [sq_nonneg ‖u.1‖]
      have hu : u = (0,0) := Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
      simp [pole,hu,normSq]
    · obtain ⟨a,b,hu,he⟩ := rotate u _ (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hn).symm
      change V u = V (pole (Real.sqrt (normSq u)))
      rw [← he,h a b hu]
  · rintro ⟨f,h⟩ a b hu u
    rw [h,h u]
    congr 1
    apply Complex.ofReal_injective
    rw [← complex_hermNormSq_eq,← complex_hermNormSq_eq,su2_preserves_hermNormSq hu]

def P (a b c s : ℝ) := a*s^2 + b*s + c

/-- Na osi wystarcza wielomian stopnia ≤ 4. Niezmienniczość usuwa wyrazy nieparzyste. -/
theorem polynomial (V : SeedPair → ℝ) (hV : Invariant V) (a d b e c : ℝ)
    (ht : ∀ t, V (pole t) = a*t^4 + d*t^3 + b*t^2 + e*t + c) :
    ∀ u, V u = P a b c (normSq u) := by
  obtain ⟨f,h⟩ := (radial V).mp hV
  have hv (t : ℝ) : f (t^2) = a*t^4 + d*t^3 + b*t^2 + e*t + c := by
    have hp := ht t
    rw [h] at hp
    simpa [pole,normSq,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hp
  intro u
  let t := Real.sqrt (normSq u)
  have he : t^2 = normSq u := Real.sq_sqrt (by unfold normSq; positivity)
  have h1 := hv t
  have h2 := hv (-t)
  rw [neg_sq] at h2
  rw [h,←he]
  unfold P
  linarith

/-- Ścisłe minimum radialne w punkcie wewnętrznym półosi wymusza dodatni współczynnik. -/
theorem classify (a b c s₀ : ℝ) (h0 : 0 < s₀)
    (hmin : ∀ s : ℝ, 0 ≤ s → s ≠ s₀ → P a b c s₀ < P a b c s) :
    0 < a ∧ ∀ s, P a b c s - P a b c s₀ = a*(s-s₀)^2 := by
  have hl : IsLocalMin (P a b c) s₀ := by
    filter_upwards [lt_mem_nhds h0] with s h
    rcases eq_or_ne s s₀ with he | he
    · exact le_of_eq (congrArg (P a b c) he.symm)
    · exact (hmin s h.le he).le
  have hd : HasDerivAt (P a b c) (2*a*s₀ + b) s₀ := by
    refine (((((hasDerivAt_id' s₀).pow 2).const_mul a).add
      ((hasDerivAt_id' s₀).const_mul b)).add_const c).congr_deriv ?_
    norm_num
    ring
  have h := hl.hasDerivAt_eq_zero hd
  have id (s : ℝ) : P a b c s - P a b c s₀ = a*(s-s₀)^2 := by
    unfold P
    linear_combination (s - s₀) * h
  refine ⟨?_,id⟩
  have ht := sub_pos.mpr (hmin (s₀+1) (by linarith) (by linarith))
  rw [id] at ht
  simpa using ht

/-- W polu Blocha występuje kwadrat `normSq u` jeszcze przed ostatnim potęgowaniem. -/
theorem adjoint (u : SeedPair) (lam v : ℝ) :
    (lam / 4) * ((1/2:ℝ)*(Matrix.trace (blochHiggs u * blochHiggs u)).re - v^2)^2 =
       (lam/4)*((normSq u)^2-v^2)^2 := by rw [blochHiggs_trace_sq_re]

end Higgs

/-! ## Ścisłe minimum względem jednej dodatniej skali -/

namespace Derrick

def E (E₂ E₄ E₀ R : ℝ) := R * E₂ + E₄ / R + R ^ 3 * E₀
def radius (E₂ E₄ E₀ : ℝ) :=
  Real.sqrt (2*E₄/(E₂+Real.sqrt (E₂^2+12*E₀*E₄)))

theorem derivative (E₂ E₄ E₀ R : ℝ) (hr : 0 < R) :
    HasDerivAt (E E₂ E₄ E₀) (E₂ - E₄/R^2 + 3*R^2*E₀) R := by
  refine ((((hasDerivAt_id' R).mul_const E₂).add
    ((hasDerivAt_const R E₄).fun_div (hasDerivAt_id' R) hr.ne')).add
    (((hasDerivAt_id' R).pow 3).mul_const E₀)).congr_deriv ?_
  norm_num
  ring

theorem balance (E₂ E₄ E₀ : ℝ) (h₂ : 0 < E₂) (h₄ : 0 < E₄) (h₀ : 0 ≤ E₀) :
    let a := radius E₂ E₄ E₀
    0 < a ∧ E₄ = E₂ * a^2 + 3*E₀*a^4 := by
  let d := Real.sqrt (E₂^2+12*E₀*E₄)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs : d^2 = E₂^2+12*E₀*E₄ := Real.sq_sqrt (by positivity)
  have hp : 0 < 2*E₄/(E₂+d) := by positivity
  intro a
  refine ⟨Real.sqrt_pos.mpr hp,?_⟩
  have ha : a^2 = 2*E₄/(E₂+d) := Real.sq_sqrt hp.le
  rw [show a^4 = (a^2)^2 by ring,ha]
  field_simp
  linear_combination hs

theorem gap (E₂ E₄ E₀ a R : ℝ) (hr : 0 < R) (_ha : 0 < a)
    (h : E₄ = E₂ * a^2 + 3*E₀*a^4) :
    E E₂ E₄ E₀ R - E E₂ E₄ E₀ a =
      (R-a)^2/R * (E₂ + E₀*((R+a)^2+2*a^2)) := by
  rw [h]
  unfold E
  field_simp
  ring

/-- Ścisłe minimum globalne na `R > 0` dla ustalonych `E₂, E₄, E₀`. -/
theorem sharp_radius (E₂ E₄ E₀ : ℝ) (h₂ : 0 < E₂) (h₄ : 0 < E₄) (h₀ : 0 ≤ E₀) :
    let a := radius E₂ E₄ E₀
    0 < a ∧ HasDerivAt (E E₂ E₄ E₀) 0 a ∧
      ∀ R, 0 < R → R ≠ a → E E₂ E₄ E₀ a < E E₂ E₄ E₀ R := by
  intro a
  obtain ⟨ha,h⟩ := balance E₂ E₄ E₀ h₂ h₄ h₀
  change 0 < a at ha
  change E₄ = E₂ * a^2 + 3*E₀*a^4 at h
  refine ⟨ha,(derivative E₂ E₄ E₀ a ha).congr_deriv ?_,?_⟩
  · rw [h]
    field_simp
    ring
  · intro R hr hne
    rw [← sub_pos, gap E₂ E₄ E₀ a R hr ha h]
    have hn : 0 < (R-a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    positivity

theorem e54 (E₂ E₄ : ℝ) (h₂ : 0 < E₂) : radius E₂ E₄ 0 = Real.sqrt (E₄/E₂) := by
  unfold radius
  rw [mul_zero,zero_mul,add_zero,Real.sqrt_sq h₂.le]
  congr 1
  field_simp
  ring

end Derrick

/-! ## Kontrola aksjomatów -/

#print axioms Higgs.rotate
#print axioms Higgs.radial
#print axioms Higgs.polynomial
#print axioms Higgs.classify
#print axioms Higgs.adjoint
#print axioms Derrick.derivative
#print axioms Derrick.balance
#print axioms Derrick.gap
#print axioms Derrick.sharp_radius
#print axioms Derrick.e54

end SeedCore.L5_HiggsSelectionAndDerrickScale

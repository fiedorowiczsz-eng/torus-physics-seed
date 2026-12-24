import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# SeedCore.L0_Seed — Warstwa 0: Kanoniczne Ziarno (Kod = Matematyka = Fizyka)

Jedyne w całej bazie źródło pierwotnych obiektów:
- `SeedPair := ℂ × ℂ` (jedyny legalny typ pary bazowej),
- `normSq`, `canonicalWedge` (klin zespolony Ω), `scalarInterval`,
- `blochX`, `blochC` (projekcja Hopfa-Blocha na S²),
- `Q` (krok kwadraturowy / ewolucja fazowa), `cayleyQ` (wymierny krok Cayleya z SID.Act0),
- `J` (antyunitarna inwolucja odbicia / przełącznik gałęzi), `F` (krok z odwróceniem osi X).

Moduł ten spaja w jednym jądrze ciągłe Ziarno `PCU` oraz dyskretny automat `SID.Act0`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L0_Seed

open Complex Real

/-- Jedyna kanoniczna para zespolona w całej bazie dowodów SEED. -/
abbrev SeedPair : Type := ℂ × ℂ

/-- Kwadrat normy 4D w `ℂ² ≅ ℝ⁴`. -/
def normSq (u : SeedPair) : ℝ :=
  ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2

/-- Kanoniczny symplektyczno-spinorowy klin zespolony `Ω(u, v) = u₁ v₂ - u₂ v₁`. -/
def canonicalWedge (u v : SeedPair) : ℂ :=
  u.1 * v.2 - u.2 * v.1

/-- Skalarny interwał Minkowskiego indukowany przez `|Ω(u, v)|²`. -/
def scalarInterval (u v : SeedPair) : ℝ :=
  4 * ‖canonicalWedge u v‖ ^ 2

/-- Osiowa składowa Blocha-Hopfa `X(u) = 2 Re(u₁ conj(u₂))`. -/
def blochX (u : SeedPair) : ℝ :=
  2 * (u.1 * star u.2).re

/-- Zespolony zegar równikowy (tarcza Blocha-Hopfa) `C(u) = (u₁ + u₂) conj(u₁ - u₂)`. -/
def blochC (u : SeedPair) : ℂ :=
  (u.1 + u.2) * star (u.1 - u.2)

/-- Ogólny operator liniowy `2×2` na `SeedPair`. -/
def linearStep (a b c d : ℂ) (u : SeedPair) : SeedPair :=
  (a * u.1 + b * u.2, c * u.1 + d * u.2)

/-- Kątowy czynnik fazowy `e^{iω}`. -/
def rot (ω : ℝ) : ℂ :=
  (Real.cos ω : ℂ) + Complex.I * (Real.sin ω : ℂ)

/-- Ciągły krok kwadraturowy `Q(ω)` w `SU(2)`. -/
def Q (ω : ℝ) (u : SeedPair) : SeedPair :=
  ((Real.cos ω : ℂ) * u.1 + Complex.I * (Real.sin ω : ℂ) * u.2,
   Complex.I * (Real.sin ω : ℂ) * u.1 + (Real.cos ω : ℂ) * u.2)

/-- Czterodziałaniowy wymierny krok Cayleya `cayleyQ(a)` (spaw z `SID.Act0`). -/
def cayleyQ (a : ℝ) (u : SeedPair) : SeedPair :=
  ((((1 - a ^ 2 : ℝ) : ℂ) * u.1 + ((2 * a : ℝ) : ℂ) * Complex.I * u.2) /
      ((1 + a ^ 2 : ℝ) : ℂ),
   (((2 * a : ℝ) : ℂ) * Complex.I * u.1 + ((1 - a ^ 2 : ℝ) : ℂ) * u.2) /
      ((1 + a ^ 2 : ℝ) : ℂ))

/-- Antyunitarna inwolucja odbicia osiowego `J(z₁, z₂) = (i conj(z₁), -i conj(z₂))`. -/
def J (u : SeedPair) : SeedPair :=
  (Complex.I * star u.1, -Complex.I * star u.2)

/-- Krok z odbiciem (przeciwny zwrot osi `X`): `F(ω) = Q(ω) ∘ J`. -/
def F (ω : ℝ) (u : SeedPair) : SeedPair :=
  Q ω (J u)

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem wedge_self_zero (u : SeedPair) : canonicalWedge u u = 0 := by
  unfold canonicalWedge
  ring

theorem wedge_antisymm (u v : SeedPair) : canonicalWedge u v = -canonicalWedge v u := by
  unfold canonicalWedge
  ring

theorem linearStep_wedge (a b c d : ℂ) (u v : SeedPair) :
    canonicalWedge (linearStep a b c d u) (linearStep a b c d v) =
      (a * d - b * c) * canonicalWedge u v := by
  unfold canonicalWedge linearStep
  ring

theorem Q_eq_linearStep (ω : ℝ) (u : SeedPair) :
    Q ω u = linearStep (Real.cos ω : ℂ) (Complex.I * (Real.sin ω : ℂ))
      (Complex.I * (Real.sin ω : ℂ)) (Real.cos ω : ℂ) u :=
  rfl

theorem Q_preserves_wedge (ω : ℝ) (u v : SeedPair) :
    canonicalWedge (Q ω u) (Q ω v) = canonicalWedge u v := by
  rw [Q_eq_linearStep, Q_eq_linearStep, linearStep_wedge]
  have hdet : (Real.cos ω : ℂ) * (Real.cos ω : ℂ) -
      (Complex.I * (Real.sin ω : ℂ)) * (Complex.I * (Real.sin ω : ℂ)) = 1 := by
    have htrig : (Real.cos ω : ℂ) ^ 2 + (Real.sin ω : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq ω
    linear_combination htrig - (Real.sin ω : ℂ) ^ 2 * Complex.I_sq
  rw [hdet, one_mul]

theorem Q_preserves_normSq (ω : ℝ) (u : SeedPair) :
    normSq (Q ω u) = normSq u := by
  unfold normSq Q
  rcases u with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have htrig : Real.cos ω ^ 2 + Real.sin ω ^ 2 = 1 := Real.cos_sq_add_sin_sq ω
  linear_combination (x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2) * htrig

theorem Q_add (ω₁ ω₂ : ℝ) (u : SeedPair) :
    Q ω₁ (Q ω₂ u) = Q (ω₁ + ω₂) u := by
  unfold Q
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
    simp [Real.cos_add, Real.sin_add] <;> ring

theorem Q_zero (u : SeedPair) : Q 0 u = u := by
  unfold Q
  simp

theorem Q_reversible (ω : ℝ) (u : SeedPair) : Q (-ω) (Q ω u) = u := by
  rw [Q_add, neg_add_cancel, Q_zero]

private lemma cayleyQ_eq_linearStep (a : ℝ) (u : SeedPair) :
    cayleyQ a u =
      linearStep
        ((((1 - a ^ 2 : ℝ) : ℂ)) / ((1 + a ^ 2 : ℝ) : ℂ))
        ((((2 * a : ℝ) : ℂ) * Complex.I) / ((1 + a ^ 2 : ℝ) : ℂ))
        ((((2 * a : ℝ) : ℂ) * Complex.I) / ((1 + a ^ 2 : ℝ) : ℂ))
        ((((1 - a ^ 2 : ℝ) : ℂ)) / ((1 + a ^ 2 : ℝ) : ℂ))
        u := by
  unfold cayleyQ linearStep
  refine Prod.ext ?_ ?_ <;> ring

theorem cayleyQ_preserves_wedge (a : ℝ) (u v : SeedPair) :
    canonicalWedge (cayleyQ a u) (cayleyQ a v) = canonicalWedge u v := by
  rw [cayleyQ_eq_linearStep, cayleyQ_eq_linearStep, linearStep_wedge]
  have hd : (1 : ℂ) + (a : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + a ^ 2).ne'
  have hdet :
      ((((1 - a ^ 2 : ℝ) : ℂ)) / ((1 + a ^ 2 : ℝ) : ℂ)) *
        ((((1 - a ^ 2 : ℝ) : ℂ)) / ((1 + a ^ 2 : ℝ) : ℂ)) -
      ((((2 * a : ℝ) : ℂ) * Complex.I) / ((1 + a ^ 2 : ℝ) : ℂ)) *
        ((((2 * a : ℝ) : ℂ) * Complex.I) / ((1 + a ^ 2 : ℝ) : ℂ)) = 1 := by
    push_cast
    field_simp [hd]
    linear_combination -4 * (a : ℂ) ^ 2 * Complex.I_sq
  rw [hdet, one_mul]

theorem cayleyQ_preserves_normSq (a : ℝ) (u : SeedPair) :
    normSq (cayleyQ a u) = normSq u := by
  unfold normSq cayleyQ
  rcases u with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  have hden : 1 + a ^ 2 ≠ 0 := (by positivity : 0 < 1 + a ^ 2).ne'
  have hdiv (z : ℂ) : z / ((1 + a ^ 2 : ℝ) : ℂ) = (((1 + a ^ 2)⁻¹ : ℝ) : ℂ) * z := by
    rw [div_eq_mul_inv, mul_comm]
    norm_cast
  rw [hdiv, hdiv, complex_norm_sq_eq, complex_norm_sq_eq,
    complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp [hden]
  ring

/-- **Spaw korzeni (PCU ↔ SID.Act0):** wymierny krok Cayleya jest dokładnie równy
ciągłemu krokowi kwadraturowemu `Q ω` dla parametru Weierstrassa `a = tan(ω / 2)`. -/
theorem cayleyQ_eq_Q_of_param (a ω : ℝ)
    (hc : Real.cos ω = (1 - a ^ 2) / (1 + a ^ 2))
    (hs : Real.sin ω = (2 * a) / (1 + a ^ 2))
    (u : SeedPair) : cayleyQ a u = Q ω u := by
  refine Prod.ext ?_ ?_ <;>
    simp only [cayleyQ, Q, hc, hs, Complex.ofReal_div] <;> ring

/-- **Kontrprzykład E140:** Operator `i • Id` zachowuje normę 4D i interwał skalarny,
ale odwraca znak klina `canonicalWedge` (`det = -1`), więc traci fazę `SU(2)`. -/
theorem e140_phase_counterexample :
    let L := linearStep Complex.I 0 0 Complex.I
    (∀ u, normSq (L u) = normSq u) ∧
    (∀ u v, scalarInterval (L u) (L v) = scalarInterval u v) ∧
    (∀ u v, canonicalWedge (L u) (L v) = -canonicalWedge u v) := by
  dsimp only
  have hw (u v : SeedPair) :
      canonicalWedge (linearStep Complex.I 0 0 Complex.I u)
        (linearStep Complex.I 0 0 Complex.I v) = -canonicalWedge u v := by
    rw [linearStep_wedge]
    have hdet : Complex.I * Complex.I - 0 * 0 = -1 := by
      simp
    rw [hdet]
    ring
  refine ⟨?_, ?_, hw⟩
  · intro u
    simp [normSq, linearStep]
  · intro u v
    unfold scalarInterval
    rw [hw, norm_neg]

/-- Tożsamość promienia Blocha-Hopfa: `X(u)² + |C(u)|² = N(u)²`. -/
theorem bloch_radius_identity (u : SeedPair) :
    blochX u ^ 2 + ‖blochC u‖ ^ 2 = normSq u ^ 2 := by
  unfold blochX blochC normSq
  rcases u with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  rw [complex_norm_sq_eq, complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

theorem Q_fixes_blochX (ω : ℝ) (u : SeedPair) : blochX (Q ω u) = blochX u := by
  unfold blochX Q
  rcases u with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have htrig : Real.cos ω ^ 2 + Real.sin ω ^ 2 = 1 := Real.cos_sq_add_sin_sq ω
  linear_combination (2 * x₁ * x₂ + 2 * y₁ * y₂) * htrig

theorem J_twice (u : SeedPair) : J (J u) = u := by
  unfold J
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp

theorem J_negates_blochX (u : SeedPair) : blochX (J u) = -blochX u := by
  unfold blochX J
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

theorem J_fixes_blochC (u : SeedPair) : blochC (J u) = blochC u := by
  unfold blochC J
  simp only [star_sub, star_mul, star_neg, Complex.star_def,
    Complex.conj_I, Complex.conj_conj]
  linear_combination -(u.1 + u.2) * (starRingEnd ℂ u.1 - starRingEnd ℂ u.2) * Complex.I_sq

theorem J_preserves_normSq (u : SeedPair) : normSq (J u) = normSq u := by
  unfold normSq J
  simp

theorem F_negates_blochX (ω : ℝ) (u : SeedPair) : blochX (F ω u) = -blochX u := by
  unfold F
  rw [Q_fixes_blochX, J_negates_blochX]

theorem F_preserves_normSq (ω : ℝ) (u : SeedPair) : normSq (F ω u) = normSq u := by
  unfold F
  rw [Q_preserves_normSq, J_preserves_normSq]

theorem Q_advances_blochC (ω : ℝ) (u : SeedPair) :
    blochC (Q ω u) = rot ω ^ 2 * blochC u := by
  simp only [blochC, Q, rot, star_sub, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring

theorem F_advances_blochC (ω : ℝ) (u : SeedPair) :
    blochC (F ω u) = rot ω ^ 2 * blochC u := by
  unfold F
  rw [Q_advances_blochC, J_fixes_blochC]

end SeedCore.L0_Seed

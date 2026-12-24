import SeedCore.L0_Seed
import SID_Canonical.Act0_UnifiedPrimitives
import ReferencePulse
import Mathlib.Data.ZMod.Basic

/-!
# SeedCore.L0_Abstract — Abstrakcyjny rdzeń algebraiczny Ziarna + dwa modele (ℂ oraz ZMod N)

Rozdziela strukturę algebraiczną Ziarna od jej realizacji w `ℂ × ℂ`:
1. Część abstrakcyjna działa nad dowolnym `CommRing R` (kalibracja nad `Field R`,
   inwolucja Kramersa i zachowanie normy `SU(2)` nad `CommRing R` + `StarRing R`),
   bez jakiegokolwiek odwołania do `ℝ`, `ℂ`, `sin` ani `cos`.
2. `ComplexModel` wiąże ten interfejs dokładnie z `SeedCore.L0_Seed`,
   `SID_Canonical.Act0_UnifiedPrimitives` oraz `Geometry85.ReferencePulse`,
   w tym pokazuje, że `L0_Seed.Q ω` jest szczególnym przypadkiem abstrakcyjnego `su2Step`.
3. `DiscreteZModModel` dostarcza drugiego, czysto skończonego modelu nad `ZMod N`.

UWAGA: szkic do kompilacji lokalnej pod Lean v4.37.0-rc1 z `-DwarningAsError=true`.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.L0_Abstract

universe u

/-! ### 1. Rdzeń nad dowolnym pierścieniem przemiennym `CommRing R` -/

abbrev Pair (R : Type u) : Type u := R × R

def wedge {R : Type u} [CommRing R] (u v : Pair R) : R :=
  u.1 * v.2 - u.2 * v.1

def linearStep {R : Type u} [CommRing R] (a b c d : R) (u : Pair R) : Pair R :=
  (a * u.1 + b * u.2, c * u.1 + d * u.2)

def det2 {R : Type u} [CommRing R] (a b c d : R) : R :=
  a * d - b * c

def referenceArea {R : Type u} [CommRing R] (a b c d origin z : R) : R :=
  wedge (linearStep a b c d (z + origin, 1)) (linearStep a b c d (origin, 1))

theorem wedge_self_zero {R : Type u} [CommRing R] (u : Pair R) :
    wedge u u = 0 := by
  unfold wedge
  ring

theorem wedge_antisymm {R : Type u} [CommRing R] (u v : Pair R) :
    wedge u v = -wedge v u := by
  unfold wedge
  ring

theorem linearStep_wedge {R : Type u} [CommRing R] (a b c d : R) (u v : Pair R) :
    wedge (linearStep a b c d u) (linearStep a b c d v) =
      det2 a b c d * wedge u v := by
  unfold wedge linearStep det2
  ring

theorem unimodular_preserves_wedge {R : Type u} [CommRing R]
    {a b c d : R} (hd : det2 a b c d = 1) (u v : Pair R) :
    wedge (linearStep a b c d u) (linearStep a b c d v) = wedge u v := by
  rw [linearStep_wedge, hd, one_mul]

theorem linearStep_comp {R : Type u} [CommRing R]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) (u : Pair R) :
    linearStep a₁ b₁ c₁ d₁ (linearStep a₂ b₂ c₂ d₂ u) =
      linearStep (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
                 (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) u := by
  apply Prod.ext <;> simp only [linearStep] <;> ring

theorem reference_signal {R : Type u} [CommRing R] (a b c d origin z : R) :
    referenceArea a b c d origin z = det2 a b c d * z := by
  unfold referenceArea
  rw [linearStep_wedge]
  unfold wedge
  ring

theorem reference_read_eq {R : Type u} [Field R]
    {a b c d : R} (origin z : R) (hd : det2 a b c d ≠ 0) :
    referenceArea a b c d origin z / referenceArea a b c d origin 1 = z := by
  rw [reference_signal, reference_signal, mul_one, mul_div_cancel_left₀ z hd]

/-! ### 2. Inwolucja Kramersa i zachowanie normy `SU(2)` nad `CommRing R` + `StarRing R` -/

section StarStructure
variable {R : Type u} [CommRing R] [StarRing R]

def kramers (u : Pair R) : Pair R :=
  (-star u.2, star u.1)

def hermNormSq (u : Pair R) : R :=
  u.1 * star u.1 + u.2 * star u.2

def su2Step (a b : R) (u : Pair R) : Pair R :=
  linearStep a (-star b) b (star a) u

theorem kramers_twice (u : Pair R) :
    kramers (kramers u) = (-u.1, -u.2) := by
  apply Prod.ext <;> simp only [kramers, star_neg, star_star]

theorem wedge_kramers_eq_hermNormSq (u : Pair R) :
    wedge u (kramers u) = hermNormSq u := by
  unfold wedge kramers hermNormSq
  ring

theorem su2_det (a b : R) :
    det2 a (-star b) b (star a) = a * star a + b * star b := by
  unfold det2
  ring

theorem su2_intertwines_kramers (a b : R) (u : Pair R) :
    su2Step a b (kramers u) = kramers (su2Step a b u) := by
  apply Prod.ext <;>
    simp only [su2Step, linearStep, kramers, star_add, star_mul, star_neg, star_star] <;>
    ring

/-- Zachowanie normy hermitowskiej przez `SU(2)` wynika wprost z `linearStep_wedge`
oraz przemienności z inwolucją Kramersa — bez użycia liczb rzeczywistych ani trygonometrii. -/
theorem su2_preserves_hermNormSq {a b : R} (hunit : a * star a + b * star b = 1) (u : Pair R) :
    hermNormSq (su2Step a b u) = hermNormSq u := by
  rw [← wedge_kramers_eq_hermNormSq, ← su2_intertwines_kramers]
  unfold su2Step
  rw [linearStep_wedge, su2_det, hunit, one_mul, wedge_kramers_eq_hermNormSq]

end StarStructure

/-! ### 3. Model 1: zgodność z `SeedCore.L0_Seed`, `SID_Canonical` i `ReferencePulse` -/

section ComplexModel

open SeedCore

theorem complex_wedge_eq (u v : L0_Seed.SeedPair) :
    wedge u v = L0_Seed.canonicalWedge u v := rfl

theorem complex_linearStep_eq (a b c d : ℂ) (u : L0_Seed.SeedPair) :
    linearStep a b c d u = L0_Seed.linearStep a b c d u := rfl

theorem complex_kramers_eq (u : L0_Seed.SeedPair) :
    kramers u = SID_Canonical.Act0_UnifiedPrimitives.kramersAntipode u := rfl

theorem complex_referenceArea_eq (f : Geometry85.ReferencePulse.Frame) (z : ℂ) :
    referenceArea f.a f.b f.c f.d f.origin z = Geometry85.ReferencePulse.area f z := rfl

theorem complex_hermNormSq_eq (u : L0_Seed.SeedPair) :
    hermNormSq u = (L0_Seed.normSq u : ℂ) := by
  unfold hermNormSq L0_Seed.normSq
  simp only [Complex.star_def]
  rw [Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_add]

/-- Krok kwadraturowy `L0_Seed.Q ω` jest dokładnie instancją abstrakcyjnego `su2Step`. -/
theorem complex_Q_eq_su2Step (ω : ℝ) (u : L0_Seed.SeedPair) :
    L0_Seed.Q ω u = su2Step (Real.cos ω : ℂ) (Complex.I * (Real.sin ω : ℂ)) u := by
  apply Prod.ext
  · simp only [L0_Seed.Q, su2Step, linearStep, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  · simp only [L0_Seed.Q, su2Step, linearStep, Complex.star_def, Complex.conj_ofReal]

theorem complex_Q_unit (ω : ℝ) :
    (Real.cos ω : ℂ) * star (Real.cos ω : ℂ) +
      (Complex.I * (Real.sin ω : ℂ)) * star (Complex.I * (Real.sin ω : ℂ)) = 1 := by
  have htrig : (Real.cos ω : ℂ) ^ 2 + (Real.sin ω : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ω
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  linear_combination htrig - (Real.sin ω : ℂ) ^ 2 * Complex.I_sq

/-- Odtworzenie `L0_Seed.Q_preserves_normSq` bezpośrednio z abstrakcyjnego `su2_preserves_hermNormSq`. -/
theorem complex_Q_preserves_normSq_from_abstract (ω : ℝ) (u : L0_Seed.SeedPair) :
    L0_Seed.normSq (L0_Seed.Q ω u) = L0_Seed.normSq u := by
  apply Complex.ofReal_injective
  rw [← complex_hermNormSq_eq, ← complex_hermNormSq_eq, complex_Q_eq_su2Step]
  exact su2_preserves_hermNormSq (complex_Q_unit ω) u

/-- Odtworzenie `act0_wedge_kramers_recovers_normSq` bezpośrednio z abstrakcyjnego `wedge_kramers_eq_hermNormSq`. -/
theorem complex_kramers_recovers_normSq_from_abstract
    (u : SID_Canonical.Act0_UnifiedPrimitives.Seed) :
    L0_Seed.canonicalWedge u (SID_Canonical.Act0_UnifiedPrimitives.kramersAntipode u) =
      (L0_Seed.normSq u : ℂ) := by
  rw [← complex_wedge_eq, ← complex_kramers_eq, wedge_kramers_eq_hermNormSq, complex_hermNormSq_eq]

end ComplexModel

/-! ### 4. Model 2: czysto dyskretny model nad `ZMod N` (bez `ℝ`, `ℂ`, `sin`, `cos`) -/

section DiscreteZModModel

theorem zmod_shear_preserves_wedge (N : ℕ) (k : ZMod N) (u v : Pair (ZMod N)) :
    wedge (linearStep 1 k 0 1 u) (linearStep 1 k 0 1 v) = wedge u v :=
  unimodular_preserves_wedge (by unfold det2; ring) u v

theorem zmod_reference_signal (N : ℕ) (a b c d origin z : ZMod N) :
    referenceArea a b c d origin z = det2 a b c d * z :=
  reference_signal a b c d origin z

end DiscreteZModModel

/-! ### 5. Testy zgodności i kontrola aksjomatów -/

#print axioms linearStep_wedge
#print axioms reference_read_eq
#print axioms su2_preserves_hermNormSq
#print axioms complex_Q_preserves_normSq_from_abstract
#print axioms complex_kramers_recovers_normSq_from_abstract
#print axioms zmod_shear_preserves_wedge

end SeedCore.L0_Abstract

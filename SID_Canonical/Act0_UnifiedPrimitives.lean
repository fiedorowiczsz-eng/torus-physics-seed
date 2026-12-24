import SeedCore.L0_Seed

/-!
# SID_Canonical.Act0_UnifiedPrimitives — Fala A migracji SID: Akt 0 na `SeedCore`

Zastępuje zdublowany `SID/Primitives.lean` bezpośrednim odwołaniem do `SeedCore.L0_Seed.SeedPair`.
Wprowadza inwolucję Kramersa `(-star u.2, star u.1)` i dowodzi, że norma 4D `L0_Seed.normSq u`
jest dokładnie równa klinowi `L0_Seed.canonicalWedge u (kramersAntipode u)`.
-/

set_option autoImplicit false
noncomputable section

namespace SID_Canonical.Act0_UnifiedPrimitives

open SeedCore

/-- Kanoniczna para ziarna bez lokalnych cieni (wprost z `SeedCore.L0_Seed`). -/
abbrev Seed : Type := L0_Seed.SeedPair

/-- Antyunitarne odwrócenie czasu Kramersa na spinorze `Seed`. -/
def kramersAntipode (u : Seed) : Seed :=
  (-star u.2, star u.1)

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **Fundamentalny spaw `Ω ↔ normSq`:** norma 4D oscylatora wyłania się wprost z klina
`canonicalWedge` z własną antypodą Kramersa. -/
theorem act0_wedge_kramers_recovers_normSq (u : Seed) :
    L0_Seed.canonicalWedge u (kramersAntipode u) = (L0_Seed.normSq u : ℂ) := by
  rcases u with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  rw [L0_Seed.normSq, complex_norm_sq_eq, complex_norm_sq_eq]
  apply Complex.ext <;>
    simp only [Complex.ofReal_add, pow_two, Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
      L0_Seed.canonicalWedge, kramersAntipode, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im] <;>
    ring

/-- Unifikacja kroku wymiernego Cayleya z ciągłym krokiem `L0_Seed.Q`. -/
theorem act0_cayley_and_Q_unification (a ω : ℝ)
    (hc : Real.cos ω = (1 - a ^ 2) / (1 + a ^ 2))
    (hs : Real.sin ω = (2 * a) / (1 + a ^ 2))
    (u : Seed) : L0_Seed.cayleyQ a u = L0_Seed.Q ω u :=
  L0_Seed.cayleyQ_eq_Q_of_param a ω hc hs u

end SID_Canonical.Act0_UnifiedPrimitives

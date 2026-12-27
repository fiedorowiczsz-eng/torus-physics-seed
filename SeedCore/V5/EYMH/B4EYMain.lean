import SeedCore.V5.EYMH.B4EYBoundary
import SeedCore.V5.EYMH.B4EYConsequences
import SeedCore.V5.EYMH.B4EYHessian
import SeedCore.V5.EYMH.B4EYProbe
import SeedCore.V5.EYMH.B4EYStatic

/-!
# Twierdzenie wariacyjne EYMH

Warunki dla słabej i mocnej postaci oraz wersji z wyznaczonymi
drugimi pochodnymi są rozdzielone. Współrzędne w `profiles` to μ, δ, W, H.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Coord SeedCore.L5_UnifiedEYMHPlebanski

variable {a b αG : ℝ} {f : Fields}

/-- Główna równoważność. Każdy warunek wariacyjny korzysta z pochodnej
rzeczywistej całki, EL korzysta z pochodnych cząstkowych, a BFM z dwóch
prawych stron rdzenia i równań strumieniowych pól materii. -/
theorem eymh_variational_principle (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) :
    (CompactStationary αG lam a b f ↔ Stationary αG lam a b f) ∧
    (Stationary αG lam a b f ↔ ∀ r ∈ Ioo a b, EulerLagrangeAt αG lam f r) ∧
    ((∀ r ∈ Ioo a b, EulerLagrangeAt αG lam f r) ↔ ∀ r ∈ Ioo a b, BFMAt αG lam f r) := by
  have he := stationary_iff_euler αG lam ha hab hf
  exact ⟨compact_iff_stationary_c1 αG lam ha hab hf, he,
    he.symm.trans (stationary_iff_bfm hα lam ha hab hf)⟩

/-- Wersja dla dodatniego N z wariacjami wewnątrz tego sektora. -/
theorem static_stationary_iff_normal (hα : αG ≠ 0) (lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : Regular a b f) (hn : StaticPatch a b f) :
    StaticStationary αG lam a b f ↔ ∀ r ∈ Ioo a b, NormalAt αG lam f r :=
  (hn.stationary_iff ha hf αG lam).trans
    (stationary_iff_normal hα lam ha hab hf (fun r hr => (hn r (mem_Icc_of_Ioo hr)).ne'))

/-- Wersja z czterema profilami i prawymi stronami wypisanymi jawnie.
Równania strumieniowe nie mają mianownika N. -/
theorem stationary_profiles_iff {μ δ W H : ℝ → ℝ} (hα : αG ≠ 0) (lam : ℝ)
    (ha : 0 < a) (hab : a < b) (hμ : C1 a b μ) (hδ : C1 a b δ)
    (hW : C1 a b W) (hH : C1 a b H) :
    Stationary αG lam a b (profiles μ δ W H) ↔ ∀ r ∈ Ioo a b,
      HasDerivAt μ (bfmMassDeriv αG lam r (1 - 2 * μ r / r)
        (W r) (deriv W r) (H r) (deriv H r)) r ∧
      HasDerivAt δ (bfmLogADeriv αG r (deriv W r) (deriv H r)) r ∧
      HasDerivAt (fun x => Real.exp (δ x) * (1 - 2 * μ x / x) * deriv W x)
        (Real.exp (δ r) * (W r * ((W r ^ 2 - 1) / r ^ 2 + H r ^ 2))) r ∧
      HasDerivAt (fun x => Real.exp (δ x) * (1 - 2 * μ x / x) * x ^ 2 * deriv H x)
        (Real.exp (δ r) * (2 * W r ^ 2 * H r + lam * r ^ 2 * H r * (H r ^ 2 - 1))) r := by
  have hf : Regular a b (profiles μ δ W H) := by
    intro i
    cases i
    · exact hμ
    · exact hδ
    · exact hW
    · exact hH
  rw [stationary_iff_bfm hα lam ha hab hf]
  exact forall_congr' fun _ => forall_congr' fun _ => and_assoc

/-- Jeśli użyjemy symbolu σ z konwencją `A = exp(-σ)`, to σ' ma przeciwny znak. -/
theorem negative_log_lapse_iff (σ : ℝ → ℝ) (αG r wp hp : ℝ) :
    HasDerivAt (fun x => -σ x) (bfmLogADeriv αG r wp hp) r ↔
      HasDerivAt σ (-bfmLogADeriv αG r wp hp) r := by
  constructor
  · intro h
    simpa only [Pi.neg_def, neg_neg] using h.neg
  · intro h
    simpa only [Pi.neg_def, neg_neg] using h.neg

/-- Pochodna kierunkowa samego działania. -/
def variationValue (αG lam a b : ℝ) (f v : Fields) : ℝ :=
  deriv (fun t => action αG lam a b (vary f v t)) 0

/-- Liniowość pierwszej wariacji w przestrzeni wszystkich kierunków klasy C¹. -/
theorem first_variation_linear (αG lam c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hf : Regular a b f) {v w : Fields} (hv : Regular a b v) (hw : Regular a b w) :
    variationValue αG lam a b f (vary v w c) =
      variationValue αG lam a b f v + c * variationValue αG lam a b f w := by
  unfold variationValue
  rw [(first_variation αG lam ha hab hf (hv.varied hw c)).deriv,
    (first_variation αG lam ha hab hf hv).deriv,
    (first_variation αG lam ha hab hf hw).deriv,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (form_integrable αG lam ha hab hf hv)
      ((form_integrable αG lam ha hab hf hw).const_mul c)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro r hr
  change firstForm αG lam r (jet f r) (jet (vary v w c) r) =
    firstForm αG lam r (jet f r) (jet v r) + c * firstForm αG lam r (jet f r) (jet w r)
  rw [jet_vary hv hw c hr]
  simp only [firstForm, pair, shift]
  ring

/-- Lokalna zasada wariacyjna na całej półosi. Każda próba ma nośnik
w pewnym dodatnim pierścieniu. Nie wymaga to istnienia całki niewłaściwej S. -/
theorem radial_stationarity_iff (hα : αG ≠ 0) (lam : ℝ)
    (hf : ∀ a b, 0 < a → a < b → Regular a b f) :
    (∀ a b, 0 < a → a < b → CompactStationary αG lam a b f) ↔
      ∀ r : ℝ, 0 < r → BFMAt αG lam f r := by
  have he : ∀ a b, 0 < a → a < b →
      (CompactStationary αG lam a b f ↔ ∀ r ∈ Ioo a b, BFMAt αG lam f r) :=
    fun a b ha hab => (compact_iff_stationary_c1 αG lam ha hab (hf a b ha hab)).trans
      (stationary_iff_bfm hα lam ha hab (hf a b ha hab))
  constructor
  · intro hs r hr
    obtain ⟨l, hl, hr'⟩ := exists_between hr
    obtain ⟨u, hu⟩ := exists_gt r
    have hlu := hr'.trans hu
    exact (he l u hl hlu).mp (hs l u hl hlu) r ⟨hr', hu⟩
  · intro hb a b ha hab
    exact (he a b ha hab).mpr fun r hr => hb r (ha.trans hr.1)

end SeedCore.V5.B4EY

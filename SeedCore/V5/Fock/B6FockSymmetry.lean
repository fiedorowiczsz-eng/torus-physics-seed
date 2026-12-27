import SeedCore.V5.Fock.B6FockEquation
import SeedCore.V5.Fock.B6FockRotations

/-!
# B6.3. Niezmienniczość operatora i równania całkowego

Działanie na funkcjach używa odwrotności macierzy. Pod działaniem pełnej
grupy punkt wyłączony przesuwa się. Dla twierdzenia prawie wszędzie to
przesunięcie nie ma znaczenia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter

variable {E : Type*}

def act (A : SO4) (Φ : S → E) : S → E := Φ ∘ turn (rotation A).symm

theorem turn_mul (A B : SO4) (u : S) :
    turn (rotation (A * B)) u = turn (rotation A) (turn (rotation B) u) :=
  congrArg (fun R => turn R u) (map_mul rotation A B)

theorem act_one (Φ : S → E) : act 1 Φ = Φ :=
  congrArg (fun R : V ≃ₗᵢ[ℝ] V => Φ ∘ turn R.symm) rotation.map_one

theorem act_mul (A B : SO4) (Φ : S → E) : act (A * B) Φ = act A (act B Φ) := by
  funext u
  change Φ ((turn (rotation (A * B))).symm u) =
    Φ ((turn (rotation B)).symm ((turn (rotation A)).symm u))
  apply congrArg Φ
  apply (turn (rotation (A * B))).injective
  rw [Homeomorph.apply_symm_apply, turn_mul, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem row_turn (R : V ≃ₗᵢ[ℝ] V) (Φ : S → E) (u : S) :
    sphereRow Φ (turn R u) ∘ turn R = sphereRow (Φ ∘ turn R) u := by
  funext v
  simp only [Function.comp_apply, sphereRow, turn_chord]

theorem integrable_turn_iff (R : V ≃ₗᵢ[ℝ] V) (Φ : S → E) (u : S) :
    Integrable (sphereRow (Φ ∘ turn R) u) surface ↔
      Integrable (sphereRow Φ (turn R u)) surface := by
  rw [← row_turn]
  exact (turn_preserving R).integrable_comp_emb (turn R).measurableEmbedding

theorem integral_turn (R : V ≃ₗᵢ[ℝ] V) (Φ : S → E) (u : S) :
    sphereIntegral (Φ ∘ turn R) u = sphereIntegral Φ (turn R u) := by
  rw [sphereIntegral, sphereIntegral, ← row_turn]
  exact (turn_preserving R).integral_comp (turn R).measurableEmbedding _

theorem fockAt_turn_iff (R : V ≃ₗᵢ[ℝ] V) (k : ℝ) (Φ : S → E) (u : S) :
    FockAt k (Φ ∘ turn R) u ↔ FockAt k Φ (turn R u) := by
  rw [FockAt, FockAt, integrable_turn_iff, integral_turn, Function.comp_apply]

theorem fockAE_turn_iff (R : V ≃ₗᵢ[ℝ] V) (k : ℝ) (Φ : S → E) :
    FockAE k (Φ ∘ turn R) ↔ FockAE k Φ := by
  have he := (turn R).measurableEmbedding.ae_map_iff (p := FockAt k Φ) (μ := surface)
  rw [(turn_preserving R).map_eq] at he
  exact (eventually_congr (ae_of_all _ (fockAt_turn_iff R k Φ))).trans he.symm

/-- Rzeczywista całka komutuje z reprezentacją SO(4) na funkcjach. -/
theorem so4_integral (A : SO4) (Φ : S → E) :
    sphereIntegral (act A Φ) = act A (sphereIntegral Φ) :=
  funext (integral_turn (rotation A).symm Φ)

theorem so4_fockAt (A : SO4) (k : ℝ) (Φ : S → E) (u : S) :
    FockAt k (act A Φ) (turn (rotation A) u) ↔ FockAt k Φ u := by
  rw [act, fockAt_turn_iff]
  change FockAt k Φ ((turn (rotation A)).symm (turn (rotation A) u)) ↔ _
  rw [Homeomorph.symm_apply_apply]

theorem so4_full (A : SO4) (k : ℝ) (Φ : S → E) :
    FockEquation k (act A Φ) ↔ FockEquation k Φ := by
  refine ⟨fun h u => (so4_fockAt A k Φ u).mp (h _), ?_⟩
  intro h v
  obtain ⟨u, rfl⟩ := (turn (rotation A)).surjective v
  exact (so4_fockAt A k Φ u).mpr (h u)

theorem so4_moving_pole (A : SO4) (k : ℝ) (Φ : S → E) (b : S) :
    FockOff k (act A Φ) (turn (rotation A) b) ↔ FockOff k Φ b := by
  constructor
  · intro h u hu
    exact (so4_fockAt A k Φ u).mp (h _ ((turn (rotation A)).injective.ne hu))
  · intro h v hv
    obtain ⟨u, rfl⟩ := (turn (rotation A)).surjective v
    exact (so4_fockAt A k Φ u).mpr (h u (fun he => hv (congrArg _ he)))

theorem so4_stabilizer (A : SO4) (hA : turn (rotation A) pole = pole) (k : ℝ) (Φ : S → E) :
    FockOff k (act A Φ) pole ↔ FockOff k Φ pole := by
  simpa only [hA] using so4_moving_pole A k Φ pole

theorem so4_ae (A : SO4) (k : ℝ) (Φ : S → E) :
    FockAE k (act A Φ) ↔ FockAE k Φ := fockAE_turn_iff (rotation A).symm k Φ

theorem so4_punctured_ae (A : SO4) {k : ℝ} {Φ : S → E} (h : FockOff k Φ pole) :
    ∀ᵐ u ∂surface.restrict {pole}ᶜ, FockAt k (act A Φ) u := by
  rw [surface_off]
  exact (so4_ae A k Φ).mpr h.ae

open Classical in
/-- Funkcja skupiona w punkcie pomijanym przez kartę. -/
def spike (u : S) : ℝ := if u = pole then 1 else 0

theorem spike_fockAt (k : ℝ) (u : S) : FockAt k spike u ↔ u ≠ pole := by
  have h : sphereRow spike u =ᵐ[surface] (fun _ => 0) := by
    filter_upwards [ae_ne pole] with v hv
    simp [sphereRow, spike, hv]
  rw [FockAt, sphereIntegral, integrable_congr h, integral_congr_ae h]
  simp [spike]

/-- Po dowolnym przypisaniu wartości w biegunie nie ma twierdzenia
o zachowaniu równania punkt po punkcie na tym samym zbiorze. -/
theorem punctured_equation_counterexample (k : ℝ) :
    FockOff k spike pole ∧ ¬ FockOff k (act minusId spike) pole := by
  refine ⟨fun u hu => (spike_fockAt k u).mpr hu, ?_⟩
  intro h
  have he : turn (rotation minusId) pole = north := Subtype.ext (minusId_action pole)
  have hn := h north north_ne_pole
  rw [← he, so4_fockAt, spike_fockAt] at hn
  exact hn rfl

end SeedCore.V5.B6Fock

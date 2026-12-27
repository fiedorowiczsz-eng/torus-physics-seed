import SeedCore.V5.Fock.B6FockBridge

/-!
# B6.3. Interfejs na trójkach L5

Identyfikacja z iloczynem trzech kopii ℝ zachowuje miarę. W szczególności
stały mnożnik zmiany współrzędnych pędu jest równy jeden.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory WithLp
open SeedCore.L5_FockSphereAndMadelungBounds

theorem triple_preserving : MeasurePreserving triple volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

theorem triple_embedding : MeasurableEmbedding triple :=
  triple_preserving.measurable.measurableEmbedding (Function.LeftInverse.injective vector_triple)

theorem chart_coordinates {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ × ℝ) :
    (chart ha (vector p)).val.ofLp = fockForward p a := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lift_coordinates (a : ℝ) (ψ : ℝ × ℝ × ℝ → E) (z : E) {u : S} (hu : u ≠ pole) :
    liftWave a (ψ ∘ triple) z u =
      fockDenom (fockInverse u.val.ofLp a) a ^ 2 • ψ (fockInverse u.val.ofLp a) := by
  simp only [liftWave, ite_eq_right hu, D, back, Function.comp_apply, triple_vector]

theorem row_coordinates (ψ : ℝ × ℝ × ℝ → E) (p : P) :
    momentumRow (ψ ∘ triple) p =
      (fun q => (momentumSq (triple p - q))⁻¹ • ψ q) ∘ triple := by
  funext q
  exact congrArg (fun r : ℝ => r⁻¹ • ψ (triple q)) (momentum_sq (p - q)).symm

theorem equation_coordinates (a g : ℝ) (ψ : ℝ × ℝ × ℝ → E) (p : P) :
    CoulombAt a g (ψ ∘ triple) p ↔
      Integrable (fun q => (momentumSq (triple p - q))⁻¹ • ψ q) volume ∧
        fockDenom (triple p) a • ψ (triple p) =
          g • ∫ q, (momentumSq (triple p - q))⁻¹ • ψ q := by
  rw [CoulombAt, momentumIntegral, row_coordinates,
    triple_preserving.integrable_comp_emb triple_embedding]
  have hi := triple_preserving.integral_comp triple_embedding
    (fun q => (momentumSq (triple p - q))⁻¹ • ψ q)
  simp only [Function.comp_apply, D, hi]

/-- Równoważność bezpośrednio w typach pędu stosowanych przez L5. -/
theorem l5_fock_equivalence {a : ℝ} (ha : 0 < a) (g : ℝ) (ψ : ℝ × ℝ × ℝ → E) (z : E) :
    (∀ p, Integrable (fun q => (momentumSq (p - q))⁻¹ • ψ q) volume ∧
      fockDenom p a • ψ p = g • ∫ q, (momentumSq (p - q))⁻¹ • ψ q) ↔
    FockOff (g / (2 * a)) (liftWave a (ψ ∘ triple) z) pole := by
  rw [← coulomb_iff_fock_off ha]
  exact ⟨fun h p => (equation_coordinates a g ψ p).mpr (h _),
    fun h p => (equation_coordinates a g ψ (vector p)).mp (h _)⟩

end SeedCore.V5.B6Fock

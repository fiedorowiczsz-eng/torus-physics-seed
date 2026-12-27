import SeedCore.V5.Fock.B6FockSurface
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# B6.3. Macierze SO(4) i kontrprzykład dla sfery z usuniętym punktem

Macierze działają na kolumnach. Macierz −I ma wyznacznik jeden
w wymiarze cztery i przeprowadza biegun północny w południowy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric MeasureTheory Matrix WithLp
open scoped RealInnerProductSpace

abbrev SO4 := ↥(Matrix.specialOrthogonalGroup (Fin 4) ℝ)

theorem rotation_norm (A : SO4) (x : V) : ‖A.val.toEuclideanLin x‖ = ‖x‖ := by
  have h : A.valᵀ * A.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp A.property.1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change (A.val *ᵥ x.ofLp) ⬝ᵥ (A.val *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

def asIsometry (A : SO4) : V ≃ₗᵢ[ℝ] V where
  toLinearMap := A.val.toEuclideanLin
  invFun := A.valᵀ.toEuclideanLin
  left_inv x := by
    change toLp 2 (A.valᵀ *ᵥ (A.val *ᵥ x.ofLp)) = x
    rw [mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp A.property.1, one_mulVec]
  right_inv x := by
    change toLp 2 (A.val *ᵥ (A.valᵀ *ᵥ x.ofLp)) = x
    rw [mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp A.property.1, one_mulVec]
  norm_map' := rotation_norm A

/-- Reprezentacja definiująca w rzeczywistych współrzędnych L5. -/
def rotation : SO4 →* (V ≃ₗᵢ[ℝ] V) where
  toFun := asIsometry
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change toLp 2 ((1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x.ofLp) = x
    rw [one_mulVec]
  map_mul' A B := by
    apply LinearIsometryEquiv.ext
    intro x
    change toLp 2 ((A.val * B.val) *ᵥ x.ofLp) = toLp 2 (A.val *ᵥ (B.val *ᵥ x.ofLp))
    rw [mulVec_mulVec]

theorem rotation_coordinates (A : SO4) (u : S) :
    (turn (rotation A) u).val.ofLp = A.val *ᵥ u.val.ofLp := rfl

theorem rotation_chord (A : SO4) (u v : S) :
    chord (turn (rotation A) u) (turn (rotation A) v) = chord u v :=
  turn_chord _ _ _

theorem rotation_preserving (A : SO4) :
    MeasurePreserving (turn (rotation A)) surface surface := turn_preserving _

def minusId : SO4 :=
  ⟨-1, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    norm_num [Matrix.det_neg]⟩

theorem minusId_action (u : S) : (turn (rotation minusId) u).val = -u.val := by
  change toLp 2 ((-1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ u.val.ofLp) = -u.val
  rw [neg_mulVec, one_mulVec]
  rfl

def north : S := ⟨-pole.val, by rw [mem_sphere, dist_zero_right, norm_neg, norm_one]⟩

theorem north_ne_pole : north ≠ pole := by
  intro h
  have hc := congrArg (fun u : S => u.val 3) h
  change -(-1 : ℝ) = -1 at hc
  norm_num at hc

theorem minusId_north : turn (rotation minusId) north = pole := by
  apply Subtype.ext
  rw [minusId_action]
  exact neg_neg _

theorem punctured_not_invariant :
    ¬ ∀ A : SO4, MapsTo (turn (rotation A)) {pole}ᶜ {pole}ᶜ := by
  intro h
  exact h minusId (show north ∈ ({pole}ᶜ : Set S) from north_ne_pole) minusId_north

theorem punctured_mapsTo_iff (R : V ≃ₗᵢ[ℝ] V) :
    MapsTo (turn R) {pole}ᶜ {pole}ᶜ ↔ turn R pole = pole := by
  constructor
  · intro hm
    have he : (turn R).symm pole = pole := by
      by_contra hn
      exact hm (show (turn R).symm pole ∈ ({pole}ᶜ : Set S) from hn)
        ((turn R).apply_symm_apply _)
    rw [← he, (turn R).apply_symm_apply, he]
  · intro h x hx he
    exact hx ((turn R).injective (Eq.trans he h.symm))

theorem ae_punctured_turn (R : V ≃ₗᵢ[ℝ] V) :
    ∀ᵐ u ∂surface, u ≠ pole ∧ turn R u ≠ pole := by
  filter_upwards [ae_ne pole, ae_ne ((turn R).symm pole)] with x hx hx'
  exact ⟨hx, fun h => hx' ((turn R).eq_symm_apply.mpr h)⟩

end SeedCore.V5.B6Fock

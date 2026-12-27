import SeedCore.V5.Fock.B6FockSolutions

/-!
# B6.3. Niestałe rozwiązania i obrót zmieniający zależność kątową

Cztery funkcje współrzędnych mają wartość własną π² dla operatora
z jądrem chordalnym. Właściwy obrót zamienia składowe czwartą i pierwszą.
W pędach wysyła to rozwiązanie radialne na rozwiązanie nieparzyste.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Real Matrix
open scoped RealInnerProductSpace
open SeedCore.L5_FockSphereAndMadelungBounds

def coordinate (i : Fin 4) (v : S) : ℝ := v.val i

def axial (u : S) : V ≃ₗᵢ[ℝ] V := (Submodule.span ℝ ({u.val} : Set V)).reflection

theorem axial_fixed (u : S) : turn (axial u) u = u :=
  Subtype.ext (Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _))

theorem axial_coordinate (i : Fin 4) (u v : S) :
    coordinate i (turn (axial u) v) = 2 * ⟪u.val, v.val⟫ * coordinate i u - coordinate i v := by
  simp only [coordinate, turn_val, axial, Submodule.reflection_singleton_apply, norm_one,
    RCLike.ofReal_one, one_pow, div_one, two_smul ℕ, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem coordinate_integrable (i : Fin 4) (u : S) :
    Integrable (sphereRow (coordinate i) u) surface := by
  have hc : Continuous (coordinate i) := by unfold coordinate; fun_prop
  refine row_of_bound (C := 1) u hc.aestronglyMeasurable ?_
  exact ae_of_all _ (fun v => (PiLp.norm_apply_le v.val i).trans_eq (norm_one v))

theorem chord_inner {u v : S} (hv : v ≠ u) :
    2 * chord u v * ⟪u.val, v.val⟫ = 2 * chord u v - 1 := by
  have hn : u.val ≠ v.val := fun h => hv (Subtype.ext h.symm)
  have he : chord u v * ‖u.val - v.val‖ ^ 2 = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))
  rw [norm_sub_sq_real, norm_one, norm_one] at he
  linarith only [he]

theorem paired_coordinate (i : Fin 4) {u v : S} (hv : v ≠ u) :
    sphereRow (coordinate i) u v + sphereRow (coordinate i ∘ turn (axial u)) u v =
      (2 * chord u v - 1) * coordinate i u := by
  rw [sphereRow, sphereRow, Function.comp_apply, axial_coordinate, ← chord_inner hv,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Pierwszy moment jest obliczony z całki, bez założenia o widmie operatora. -/
theorem integral_coordinate (i : Fin 4) (u : S) :
    sphereIntegral (coordinate i) u = π ^ 2 * coordinate i u := by
  have h₁ := coordinate_integrable i u
  have h₂ : Integrable (sphereRow (coordinate i ∘ turn (axial u)) u) surface :=
    (integrable_turn_iff _ _ _).mpr (coordinate_integrable _ _)
  have hsum : sphereIntegral (coordinate i) u +
      sphereIntegral (coordinate i ∘ turn (axial u)) u = (2 * π ^ 2) * coordinate i u := by
    calc
      _ = ∫ v, (2 * chord u v - 1) * coordinate i u ∂surface := by
        rw [sphereIntegral, sphereIntegral, ← integral_add h₁ h₂]
        exact integral_congr_ae ((ae_ne u).mono (fun _ hv => paired_coordinate i hv))
      _ = _ := by
        rw [integral_mul_const, integral_sub ((integrable_chord u).const_mul 2)
          (integrable_const 1), integral_const_mul, integral_chord, integral_const, surface_area,
          smul_eq_mul]
        ring
  rw [integral_turn, axial_fixed] at hsum
  linarith only [hsum]

theorem coordinate_solution (i : Fin 4) : FockEquation ((π ^ 2)⁻¹) (coordinate i) := by
  intro u
  refine ⟨coordinate_integrable i u, ?_⟩
  rw [integral_coordinate, smul_eq_mul, inv_mul_cancel_left₀ (show π ^ 2 ≠ 0 by positivity)]

/-- Dwie transpozycje dają wyznacznik +1. -/
def reverseAxes : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

def exchange : SO4 :=
  ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix reverseAxes id, by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · rw [transpose_submatrix, transpose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul, submatrix_one_equiv]
    · rw [det_permute, det_one, reverseAxes, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
      norm_num⟩

theorem exchange_coordinate : act exchange (coordinate 3) = coordinate 0 := by
  funext u
  obtain ⟨v, rfl⟩ := (turn (rotation exchange)).surjective u
  change coordinate 3 ((turn (rotation exchange)).symm (turn (rotation exchange) v)) = _
  rw [Homeomorph.symm_apply_apply]
  have he := congrFun (rotation_coordinates exchange v) 0
  change coordinate 0 (turn (rotation exchange) v) =
    ((1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v.val.ofLp) (reverseAxes 0) at he
  rw [one_mulVec, show reverseAxes 0 = 3 by decide] at he
  exact he.symm

variable {a : ℝ} (ha : 0 < a)

def coordinateMomentum (i : Fin 4) : MomentumSolutions a (2 * a / π ^ 2) ℝ :=
  (solutionEquiv ha (2 * a / π ^ 2) ℝ).symm
    ⟨coordinate i, by
      rw [show 2 * a / π ^ 2 / (2 * a) = (π ^ 2)⁻¹ by field_simp]
      exact coordinate_solution i⟩

include ha

theorem coordinate_lift (i : Fin 4) :
    (solutionEquiv ha _ ℝ (coordinateMomentum ha i)).val = coordinate i := by
  rw [coordinateMomentum, Equiv.apply_symm_apply]

theorem exchange_momentum :
    solutionAction ha _ ℝ exchange (coordinateMomentum ha 3) = coordinateMomentum ha 0 := by
  change rotateSolution ha exchange (coordinateMomentum ha 3) = coordinateMomentum ha 0
  apply (solutionEquiv ha _ ℝ).injective
  apply Subtype.ext
  rw [solution_intertwine, coordinate_lift, coordinate_lift, exchange_coordinate]

/-- Obrót łączy dwie jawne, odmienne funkcje pędów przy tym samym sprzężeniu. -/
theorem rotated_pair (p : P) :
    (coordinateMomentum ha 3).val p = (a ^ 2 - ‖p‖ ^ 2) / (a ^ 2 + ‖p‖ ^ 2) ^ 3 ∧
    (solutionAction ha _ ℝ exchange (coordinateMomentum ha 3)).val p =
      2 * a * p 0 / (a ^ 2 + ‖p‖ ^ 2) ^ 3 := by
  rw [exchange_momentum]
  have hd := D_pos ha p
  change (D a p ^ 2)⁻¹ * ((a ^ 2 - momentumSq (triple p)) / D a p) = _ ∧
    (D a p ^ 2)⁻¹ * (2 * a * p 0 / D a p) = _
  rw [momentum_sq, ← D_eq]
  constructor <;> field_simp

end SeedCore.V5.B6Fock

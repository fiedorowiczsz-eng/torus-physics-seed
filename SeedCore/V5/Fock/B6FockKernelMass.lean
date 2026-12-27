import SeedCore.V5.Fock.B6FockPole
import SeedCore.V5.Fock.B6FockRadial
import SeedCore.V5.Fock.B6FockRotations
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# B6.3. Całkowalność osobliwości i masa jądra

Dwa antypodyczne wiersze po zsumowaniu dają całkę radialną.
Przechodniość grupy izometrii przenosi wynik do każdego punktu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric MeasureTheory Real
open scoped InnerProductSpace
open SeedCore.L5_FockSphereAndMadelungBounds

theorem north_chart : north = chart one_pos 0 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [north, pole, southPole, chart, forward, fockForward, fockDenom,
    momentumSq, triple]

theorem pair_formula (p : P) :
    J 1 p • (chord north (chart one_pos p) + chord pole (chart one_pos p)) =
      pairProfile ‖p‖ := by
  have hd : D 1 p = 1 + ‖p‖ ^ 2 := by rw [D_eq, one_pow]
  rw [smul_eq_mul, pairProfile, ← hd]
  apply (eq_div_iff (pow_pos (D_pos one_pos p) 2).ne').mpr
  rw [mul_add, add_mul, north_chart, weighted_kernel one_pos, weighted_pole one_pos]
  simp [D_eq, coulomb]
  ring

theorem pair_integrable :
    Integrable (fun v => chord north v + chord pole v) surface := by
  rw [integrable_chart_iff one_pos]
  simp_rw [pair_formula]
  exact pair_radial_integrable

theorem pair_integral :
    (∫ v, chord north v + chord pole v ∂surface) = 4 * π ^ 2 := by
  rw [integral_chart one_pos]
  simp_rw [pair_formula]
  exact pair_radial_integral

theorem exists_turn (u v : S) : ∃ R : V ≃ₗᵢ[ℝ] V, turn R u = v := by
  refine ⟨(Submodule.span ℝ ({u.val - v.val} : Set V))ᗮ.reflection, ?_⟩
  exact Subtype.ext (Submodule.reflection_sub ((norm_one u).trans (norm_one v).symm))

theorem chord_nonneg (u v : S) : 0 ≤ chord u v := inv_nonneg.mpr (sq_nonneg _)

theorem chord_measurable (u : S) : Measurable (chord u) := by
  unfold chord
  fun_prop

theorem integrable_chord (u : S) : Integrable (chord u) surface := by
  have h : Integrable (chord north) surface := by
    refine pair_integrable.mono' (chord_measurable north).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (chord_nonneg _ _)]
    exact le_add_of_nonneg_right (chord_nonneg _ _)
  obtain ⟨R, rfl⟩ := exists_turn north u
  rw [← (turn_preserving R).integrable_comp_emb (turn R).measurableEmbedding,
    show chord (turn R north) ∘ turn R = chord north from funext (turn_chord R north)]
  exact h

theorem integral_chord_eq (u v : S) :
    (∫ w, chord u w ∂surface) = ∫ w, chord v w ∂surface := by
  obtain ⟨R, rfl⟩ := exists_turn u v
  have h := (turn_preserving R).integral_comp (turn R).measurableEmbedding (chord (turn R u))
  simpa only [turn_chord] using h

/-- Norma w L¹ względem standardowej miary powierzchniowej. -/
theorem integral_chord (u : S) : (∫ v, chord u v ∂surface) = 2 * π ^ 2 := by
  have h := pair_integral
  rw [integral_add (integrable_chord north) (integrable_chord pole),
    integral_chord_eq north u, integral_chord_eq pole u] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem row_of_bound (u : S) {Φ : S → E} {C : ℝ} (hm : AEStronglyMeasurable Φ surface)
    (hb : ∀ᵐ v ∂surface, ‖Φ v‖ ≤ C) : Integrable (sphereRow Φ u) surface :=
  (integrable_chord u).smul_bdd C hm hb

theorem integral_bound (u : S) {Φ : S → E} {C : ℝ} (hm : AEStronglyMeasurable Φ surface)
    (hb : ∀ᵐ v ∂surface, ‖Φ v‖ ≤ C) : ‖sphereIntegral Φ u‖ ≤ 2 * π ^ 2 * C := by
  calc
    _ ≤ ∫ v, ‖sphereRow Φ u v‖ ∂surface := norm_integral_le_integral_norm _
    _ ≤ ∫ v, chord u v * C ∂surface := by
      refine integral_mono_ae (row_of_bound u hm hb).norm ((integrable_chord u).mul_const C) ?_
      filter_upwards [hb] with v hv
      change ‖sphereRow Φ u v‖ ≤ chord u v * C
      rw [sphereRow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (chord_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left hv (chord_nonneg _ _)
    _ = _ := by rw [integral_mul_const, integral_chord]

variable [CompleteSpace E]

theorem constant_solution (c : E) : FockEquation ((2 * π ^ 2)⁻¹) (fun _ => c) := by
  intro u
  refine ⟨(integrable_chord u).smul_const c, ?_⟩
  change c = (2 * π ^ 2)⁻¹ • ∫ v, chord u v • c ∂surface
  rw [integral_smul_const, integral_chord, inv_smul_smul₀ (by positivity)]

/-- Rozwiązanie z niezerową amplitudą dla dowolnego c ≠ 0, przy g = a/π². -/
theorem radial_solution {a : ℝ} (ha : 0 < a) (c : E) :
    CoulombEquation a (a / π ^ 2) (fun p => ((a ^ 2 + ‖p‖ ^ 2) ^ 2)⁻¹ • c) ∧
    Integrable (fun p : P => ((a ^ 2 + ‖p‖ ^ 2) ^ 2)⁻¹ • c) volume := by
  have hk : a / π ^ 2 / (2 * a) = (2 * π ^ 2)⁻¹ := by field_simp
  have h := (full_sphere_lower_iff ha (a / π ^ 2) (fun _ => c)).mp
    (by rw [hk]; exact constant_solution c)
  have he : lowerWave ha (fun _ => c) = (fun p : P => ((a ^ 2 + ‖p‖ ^ 2) ^ 2)⁻¹ • c) := by
    funext p
    rw [lowerWave, D_eq]
  rw [he] at h
  exact ⟨h.1, h.2.1⟩

end SeedCore.V5.B6Fock

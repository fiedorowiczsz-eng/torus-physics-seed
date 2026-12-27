import SeedCore.V5.Fock.B6FockKernelMass
import Mathlib.MeasureTheory.Function.L2Space

/-!
# B6.3. Dziedzina całki osobliwej

Dla danych w L¹ na sferze dowodzimy całkowalności wierszy prawie wszędzie.
Dla danych pędowych podajemy warunek ważony i naturalną tożsamość kwadratową.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric MeasureTheory Real Filter

theorem chord_comm (u v : S) : chord u v = chord v u := by
  rw [chord, chord, norm_sub_rev]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem column_integrable (Φ : S → E) (v : S) :
    Integrable (fun u => sphereRow Φ u v) surface := by
  have he : (fun u => sphereRow Φ u v) = (fun u => chord v u • Φ v) := by
    funext u
    rw [sphereRow, chord_comm u v]
  rw [he]
  exact (integrable_chord v).smul_const _

theorem column_norm_integral (Φ : S → E) (v : S) :
    (∫ u, ‖sphereRow Φ u v‖ ∂surface) = (2 * π ^ 2) * ‖Φ v‖ := by
  calc
    _ = ∫ u, chord v u * ‖Φ v‖ ∂surface := by
      apply integral_congr_ae
      filter_upwards with u
      rw [sphereRow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (chord_nonneg _ _),
        chord_comm u v]
    _ = _ := by rw [integral_mul_const, integral_chord]

theorem joint_integrable {Φ : S → E} (h : Integrable Φ surface) :
    Integrable (fun z : S × S => sphereRow Φ z.1 z.2) (surface.prod surface) := by
  have hm : Measurable (fun z : S × S => chord z.1 z.2) := by unfold chord; fun_prop
  have hj : AEStronglyMeasurable (fun z : S × S => sphereRow Φ z.1 z.2) (surface.prod surface) :=
    hm.aestronglyMeasurable.smul h.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hj).mpr ⟨ae_of_all _ (column_integrable Φ), ?_⟩
  change Integrable (fun v => ∫ u, ‖sphereRow Φ u v‖ ∂surface) surface
  simp_rw [column_norm_integral]
  exact h.norm.const_mul _

theorem integrable_rows_ae {Φ : S → E} (h : Integrable Φ surface) :
    ∀ᵐ u ∂surface, Integrable (sphereRow Φ u) surface :=
  (joint_integrable h).prod_right_ae

theorem integrable_sphereIntegral {Φ : S → E} (h : Integrable Φ surface) :
    Integrable (sphereIntegral Φ) surface := (joint_integrable h).integral_prod_left

theorem integral_norm_bound {Φ : S → E} (h : Integrable Φ surface) :
    (∫ u, ‖sphereIntegral Φ u‖ ∂surface) ≤ 2 * π ^ 2 * ∫ v, ‖Φ v‖ ∂surface := by
  have hj := joint_integrable h
  calc
    _ ≤ ∫ u, ∫ v, ‖sphereRow Φ u v‖ ∂surface ∂surface :=
      integral_mono (integrable_sphereIntegral h).norm hj.integral_norm_prod_left
        (fun u => norm_integral_le_integral_norm (sphereRow Φ u))
    _ = ∫ v, ∫ u, ‖sphereRow Φ u v‖ ∂surface ∂surface :=
      (integral_prod _ hj.norm).symm.trans (integral_prod_symm _ hj.norm)
    _ = _ := by
      simp_rw [column_norm_integral]
      rw [integral_const_mul]

variable {a : ℝ} (ha : 0 < a)
include ha

theorem lift_measurable {ψ : P → E} (h : AEStronglyMeasurable ψ volume) (z : E) :
    AEStronglyMeasurable (liftWave a ψ z) surface := by
  rw [← (chart_preserving ha).map_eq, (chart_embedding ha).aestronglyMeasurable_map_iff]
  apply AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  simp only [Function.comp_def, liftWave_chart]
  exact ((continuous_D a).pow 2).aestronglyMeasurable.smul h

theorem lift_L1_iff (ψ : P → E) (z : E) :
    Integrable (liftWave a ψ z) surface ↔ Integrable (fun p => (D a p)⁻¹ • ψ p) volume := by
  have he (p : P) : J a p • liftWave a ψ z (chart ha p) =
      (2 * a) ^ 3 • ((D a p)⁻¹ • ψ p) := by
    have hd := D_pos ha p
    rw [liftWave_chart, smul_smul, smul_smul, J, scale]
    congr 1
    field_simp
  rw [integrable_chart_iff ha]
  simp_rw [he]
  exact integrable_fun_smul_iff (show (2 * a) ^ 3 ≠ 0 by positivity) _

/-- Wystarczający globalny warunek dla prawie każdego pędu. -/
theorem integrable_momentum_rows_ae {ψ : P → E}
    (h : Integrable (fun p => (D a p)⁻¹ • ψ p) volume) :
    ∀ᵐ p ∂volume, Integrable (momentumRow ψ p) volume := by
  have hf := integrable_rows_ae ((lift_L1_iff ha ψ 0).mpr h)
  have he := (ae_chart ha (fun u => Integrable (sphereRow (liftWave a ψ 0) u) surface)).mp hf
  exact he.mono (fun p hp => (row_integrable_iff ha ψ 0 p).mp hp)

theorem lift_square_weight (ψ : P → E) (z : E) (p : P) :
    J a p • ‖liftWave a ψ z (chart ha p)‖ ^ 2 =
      (2 * a) ^ 3 • (D a p * ‖ψ p‖ ^ 2) := by
  have hd := D_pos ha p
  rw [liftWave_chart, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    smul_eq_mul, smul_eq_mul, J, scale]
  field_simp

theorem lift_L2_iff {ψ : P → E} (h : AEStronglyMeasurable ψ volume) (z : E) :
    MemLp (liftWave a ψ z) 2 surface ↔
      Integrable (fun p => D a p * ‖ψ p‖ ^ 2) volume := by
  rw [memLp_two_iff_integrable_sq_norm (lift_measurable ha h z), integrable_chart_iff ha]
  simp_rw [lift_square_weight ha]
  exact integrable_fun_smul_iff (show (2 * a) ^ 3 ≠ 0 by positivity) _

theorem integral_lift_square (ψ : P → E) (z : E) :
    (∫ u, ‖liftWave a ψ z u‖ ^ 2 ∂surface) = (2 * a) ^ 3 * ∫ p, D a p * ‖ψ p‖ ^ 2 := by
  rw [integral_chart ha]
  simp_rw [lift_square_weight ha]
  exact integral_smul _ _

theorem energy_implies_rows_ae {ψ : P → E} (h : AEStronglyMeasurable ψ volume)
    (hi : Integrable (fun p => D a p * ‖ψ p‖ ^ 2) volume) :
    ∀ᵐ p ∂volume, Integrable (momentumRow ψ p) volume := by
  have h₂ := (lift_L2_iff ha h 0).mpr hi
  exact integrable_momentum_rows_ae ha ((lift_L1_iff ha ψ 0).mp (h₂.integrable (by norm_num)))

end SeedCore.V5.B6Fock

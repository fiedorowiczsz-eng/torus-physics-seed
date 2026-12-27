import SeedCore.V5.Fock.B6FockBounds
import SeedCore.V5.Fock.B6FockMomentum

/-!
# B6.3. Oszacowanie operatora na funkcjach kwadratowo całkowalnych

Całka z każdego wiersza dodatniego jądra jest równa 2π².
Używamy jej jako wagi w nierówności kwadratowej, bez zakładania
kwadratowej całkowalności samego jądra.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Real Filter
open scoped ENNReal

theorem integral_of_operator {φ : S → ℝ} (h : Integrable φ surface) :
    (∫ u, sphereIntegral φ u ∂surface) = 2 * π ^ 2 * ∫ v, φ v ∂surface := by
  have hc (v : S) : (∫ u, sphereRow φ u v ∂surface) = 2 * π ^ 2 * φ v := by
    have he : (fun u => sphereRow φ u v) = (fun u => chord v u * φ v) := by
      funext u
      rw [sphereRow, smul_eq_mul, chord_comm u v]
    rw [he, integral_mul_const, integral_chord]
  have hj := joint_integrable h
  calc
    _ = ∫ v, ∫ u, sphereRow φ u v ∂surface ∂surface :=
      (integral_prod _ hj).symm.trans (integral_prod_symm _ hj)
    _ = _ := by
      simp_rw [hc]
      rw [integral_const_mul]

variable {E : Type*} [NormedAddCommGroup E]

theorem so4_memLp (A : SO4) (Φ : S → E) (p : ℝ≥0∞) :
    MemLp (act A Φ) p surface ↔ MemLp Φ p surface := by
  let R := (rotation A).symm
  have h := (turn R).measurableEmbedding.memLp_map_measure_iff
    (g := Φ) (μ := surface) (p := p)
  rw [(turn_preserving R).map_eq] at h
  exact h.symm

variable [NormedSpace ℝ E]

theorem row_square_bound {Φ : S → E} {u : S} (h : Integrable (sphereRow Φ u) surface)
    (h₂ : Integrable (sphereRow (fun v => ‖Φ v‖ ^ 2) u) surface) :
    ‖sphereIntegral Φ u‖ ^ 2 ≤ (2 * π ^ 2) * sphereIntegral (fun v => ‖Φ v‖ ^ 2) u := by
  let m := 2 * π ^ 2
  let t := ∫ v, ‖sphereRow Φ u v‖ ∂surface
  let φ := fun v => ‖Φ v‖ ^ 2
  have hm : 0 < m := by unfold m; positivity
  have hp (v : S) : (2 * t * m) * ‖sphereRow Φ u v‖ ≤
      t ^ 2 * chord u v + m ^ 2 * sphereRow φ u v := by
    rw [sphereRow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (chord_nonneg _ _),
      sphereRow, smul_eq_mul]
    dsimp only [φ]
    linarith only [mul_nonneg (chord_nonneg u v) (sq_nonneg (t - m * ‖Φ v‖))]
  have hl := (integrable_chord u).const_mul (t ^ 2)
  have hr := h₂.const_mul (m ^ 2)
  have hi := integral_mono (h.norm.const_mul (2 * t * m)) (hl.add hr) hp
  rw [integral_const_mul, integral_add' hl hr, integral_const_mul, integral_const_mul,
    integral_chord] at hi
  change 2 * t * m * t ≤ t ^ 2 * m + m ^ 2 * sphereIntegral φ u at hi
  have ht : ‖sphereIntegral Φ u‖ ≤ t := norm_integral_le_integral_norm (sphereRow Φ u)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  change t ^ 2 ≤ m * sphereIntegral φ u
  apply le_of_mul_le_mul_left _ hm
  linarith only [hi]

/-- Brak dodatkowego założenia o istnieniu wierszy całki dla danych z L². -/
theorem sphereIntegral_L2 {Φ : S → E} (h : MemLp Φ 2 surface) :
    MemLp (sphereIntegral Φ) 2 surface ∧
    (∫ u, ‖sphereIntegral Φ u‖ ^ 2 ∂surface) ≤
      (2 * π ^ 2) ^ 2 * ∫ v, ‖Φ v‖ ^ 2 ∂surface := by
  have h₁ := h.integrable (by norm_num)
  have h₂ := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hm := (integrable_sphereIntegral h₁).aestronglyMeasurable
  have hb : ∀ᵐ u ∂surface, ‖sphereIntegral Φ u‖ ^ 2 ≤
      2 * π ^ 2 * sphereIntegral (fun v => ‖Φ v‖ ^ 2) u := by
    filter_upwards [integrable_rows_ae h₁, integrable_rows_ae h₂] with u hu hv
    exact row_square_bound hu hv
  have hi := (integrable_sphereIntegral h₂).const_mul (2 * π ^ 2)
  have ht : Integrable (fun u => ‖sphereIntegral Φ u‖ ^ 2) surface := by
    refine hi.mono' (hm.norm.pow 2) ?_
    filter_upwards [hb] with u hu
    exact (Real.norm_of_nonneg (sq_nonneg ‖sphereIntegral Φ u‖)).le.trans hu
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).mpr ht, (integral_mono_ae ht hi hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_of_operator h₂, ← mul_assoc, ← sq]

theorem so4_energy {a : ℝ} (ha : 0 < a) (A : SO4) (ψ : P → E) (z : E) :
    (∫ p, D a p * ‖inMomentum ha A ψ z p‖ ^ 2) = ∫ p, D a p * ‖ψ p‖ ^ 2 := by
  apply mul_left_cancel₀ (show (2 * a) ^ 3 ≠ 0 by positivity)
  rw [← integral_lift_square ha (inMomentum ha A ψ z) 0, ← integral_lift_square ha ψ z]
  calc
    _ = ∫ u, ‖act A (liftWave a ψ z) u‖ ^ 2 ∂surface := by
      apply integral_congr_ae
      filter_upwards [lift_lower_ae ha (act A (liftWave a ψ z)) 0] with u hu
      exact congrArg (fun x : E => ‖x‖ ^ 2) hu
    _ = _ := (turn_preserving (rotation A).symm).integral_comp
      (turn (rotation A).symm).measurableEmbedding (fun u => ‖liftWave a ψ z u‖ ^ 2)

end SeedCore.V5.B6Fock

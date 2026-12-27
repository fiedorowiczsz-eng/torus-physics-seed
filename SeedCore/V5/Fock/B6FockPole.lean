import SeedCore.V5.Fock.B6FockBridge

/-!
# B6.3. Usunięty biegun

W punkcie nieobjętym kartą iloczyn trzech wag jest stały.
Daje to dokładny warunek rozszerzenia w języku przestrzeni pędów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory
open SeedCore.L5_FockSphereAndMadelungBounds

theorem pole_chord_sq (v : S) : ‖pole.val - v.val‖ ^ 2 = 2 * (1 + v.val 3) := by
  rw [← chord_sq, chordSq4_onS3 (seedSphere pole) (seedSphere v), Fin.sum_univ_four]
  change 2 - 2 * (0 * v.val 0 + 0 * v.val 1 + 0 * v.val 2 + -1 * v.val 3) = _
  ring

variable {a : ℝ} (ha : 0 < a)
include ha

theorem pole_kernel (q : P) : chord pole (chart ha q) = D a q / (4 * a ^ 2) := by
  have h : 1 + forward a q 3 = 2 * a ^ 2 / D a q := fock_conformal_factor (triple q) ha
  have hd := D_pos ha q
  rw [chord, pole_chord_sq, chart_val, h, show (4 : ℝ) = 2 ^ 2 by norm_num]
  field_simp

theorem weighted_pole (q : P) :
    J a q * chord pole (chart ha q) * D a q ^ 2 = 2 * a := by
  have hd := D_pos ha q
  rw [pole_kernel ha, J, scale, show (4 : ℝ) = 2 ^ 2 by norm_num]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pole_row (ψ : P → E) (z : E) (q : P) :
    J a q • sphereRow (liftWave a ψ z) pole (chart ha q) = (2 * a) • ψ q := by
  rw [sphereRow, liftWave_chart]
  simp only [smul_smul, ← mul_assoc, weighted_pole ha]

theorem pole_integrable_iff (ψ : P → E) (z : E) :
    Integrable (sphereRow (liftWave a ψ z) pole) surface ↔ Integrable ψ volume := by
  rw [integrable_chart_iff ha]
  simp_rw [pole_row ha]
  exact integrable_fun_smul_iff (show 2 * a ≠ 0 by positivity) ψ

theorem pole_integral (ψ : P → E) (z : E) :
    sphereIntegral (liftWave a ψ z) pole = (2 * a) • ∫ q, ψ q := by
  rw [sphereIntegral, integral_chart ha]
  simp_rw [pole_row ha]
  exact integral_smul _ _

/-- Dwustronne kryterium punktowego rozszerzenia na całą sferę. -/
theorem full_sphere_iff (g : ℝ) (ψ : P → E) (z : E) :
    FockEquation (g / (2 * a)) (liftWave a ψ z) ↔
      CoulombEquation a g ψ ∧ Integrable ψ volume ∧ z = g • ∫ q, ψ q := by
  rw [extension_iff ha, pole_integrable_iff ha, pole_integral ha, smul_smul,
    div_mul_cancel₀ _ (show 2 * a ≠ 0 by positivity)]

theorem full_sphere_lower_iff (g : ℝ) (Φ : S → E) :
    FockEquation (g / (2 * a)) Φ ↔ CoulombEquation a g (lowerWave ha Φ) ∧
      Integrable (lowerWave ha Φ) volume ∧ Φ pole = g • ∫ q, lowerWave ha Φ q := by
  rw [← full_sphere_iff ha, lift_lower]

theorem unique_extension_iff (g : ℝ) (ψ : P → E) :
    (∃! z, FockEquation (g / (2 * a)) (liftWave a ψ z)) ↔
      CoulombEquation a g ψ ∧ Integrable ψ volume := by
  constructor
  · rintro ⟨z, hz, _⟩
    obtain ⟨hc, hi, _⟩ := (full_sphere_iff ha g ψ z).mp hz
    exact ⟨hc, hi⟩
  · rintro ⟨hc, hi⟩
    exact unique_extension ha g ψ hc ((pole_integrable_iff ha ψ 0).mpr hi)

end SeedCore.V5.B6Fock

import SeedCore.V5.Fock.B6FockBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# B6.3. Niezależne od punktu oszacowanie osobliwej części jądra

Po odjęciu od jądra jego obcięcia na poziomie n otrzymujemy dodatnią
część nadwyżki. Jej masa jest stała w każdym wierszu i kolumnie,
a przy n → ∞ maleje do zera. To pozwala kontrolować rozwiązania samego
równania również bez założenia ich ograniczoności.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set MeasureTheory Filter
open scoped Topology

/-- Nieujemna reszta po obcięciu jądra na poziomie n. -/
def high (n : ℕ) (u v : S) : ℝ := max (chord u v - n) 0

def highMass (n : ℕ) : ℝ := ∫ v, high n pole v ∂surface

def highOp (n : ℕ) (f : S → ℝ) (u : S) : ℝ := ∫ v, high n u v * f v ∂surface

theorem high_nonneg (n : ℕ) (u v : S) : 0 ≤ high n u v := le_max_right _ _

theorem high_le (n : ℕ) (u v : S) : high n u v ≤ chord u v :=
  max_le (sub_le_self _ (Nat.cast_nonneg _)) (chord_nonneg u v)

theorem high_comm (n : ℕ) (u v : S) : high n u v = high n v u := by
  rw [high, high, chord_comm u v]

theorem high_integrable (n : ℕ) (u : S) : Integrable (high n u) surface :=
  ((integrable_chord u).sub (integrable_const (n : ℝ))).sup (integrable_const 0)

theorem high_uniform (n : ℕ) (u : S) : (∫ v, high n u v ∂surface) = highMass n := by
  obtain ⟨R, rfl⟩ := exists_turn pole u
  have he := (turn_preserving R).integral_comp (turn R).measurableEmbedding (high n (turn R pole))
  simpa only [high, highMass, turn_chord] using he.symm

theorem highMass_tendsto : Tendsto highMass atTop (𝓝 0) := by
  have hp (v : S) : Tendsto (fun n => high n pole v) atTop (𝓝 (0 : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (chord pole v)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (max_eq_right (sub_nonpos.mpr (hN.le.trans (Nat.cast_le.mpr hn)))).symm
  have hb (n : ℕ) (v : S) : ‖high n pole v‖ ≤ chord pole v := by
    rw [Real.norm_of_nonneg (high_nonneg _ _ _)]
    exact high_le _ _ _
  have ht := tendsto_integral_of_dominated_convergence (μ := surface)
    (F := fun n => high n pole) (f := fun _ => (0 : ℝ)) (chord pole)
    (fun n => (high_integrable n pole).aestronglyMeasurable) (integrable_chord pole)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ hp)
  rw [integral_zero] at ht
  exact ht

theorem exists_small_high (k : ℝ) : ∃ n : ℕ, |k| * highMass n < 1/2 := by
  have ht : Tendsto (fun n => |k| * highMass n) atTop (𝓝 0) := by
    simpa only [mul_zero] using highMass_tendsto.const_mul |k|
  exact (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).exists

theorem high_column (n : ℕ) (f : S → ℝ) (v : S) :
    (∫ u, high n u v * f v ∂surface) = highMass n * f v := by
  simp_rw [high_comm n _ v]
  rw [integral_mul_const, high_uniform]

theorem high_joint (n : ℕ) {f : S → ℝ} (hf : Integrable f surface) :
    Integrable (fun z : S × S => high n z.1 z.2 * f z.2) (surface.prod surface) := by
  have hm : Measurable (fun z : S × S => high n z.1 z.2) := by unfold high chord; fun_prop
  refine (joint_integrable hf).norm.mono'
    (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd) ?_
  filter_upwards with z
  rw [norm_mul, Real.norm_of_nonneg (high_nonneg _ _ _), sphereRow, norm_smul,
    Real.norm_of_nonneg (chord_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (high_le _ _ _) (norm_nonneg _)

theorem high_integral (n : ℕ) {f : S → ℝ} (hf : Integrable f surface) :
    (∫ u, highOp n f u ∂surface) = highMass n * ∫ v, f v ∂surface := by
  have hj := high_joint n hf
  calc
    _ = ∫ v, ∫ u, high n u v * f v ∂surface ∂surface :=
      (integral_prod _ hj).symm.trans (integral_prod_symm _ hj)
    _ = _ := by
      simp_rw [high_column]
      rw [integral_const_mul]

/-- Dodatnia funkcja z L¹ zdominowana przez zwężający operator resztowy znika. -/
theorem high_vanish {n : ℕ} {k : ℝ} {f : S → ℝ} (hf : Integrable f surface) (h₀ : 0 ≤ f)
    (hk : |k| * highMass n < 1/2) (h : ∀ᵐ u ∂surface, f u ≤ |k| * highOp n f u) :
    f =ᵐ[surface] 0 := by
  have hi : Integrable (highOp n f) surface := (high_joint n hf).integral_prod_left
  have hle := integral_mono_ae hf (hi.const_mul |k|) h
  rw [integral_const_mul, high_integral n hf, ← mul_assoc] at hle
  apply (integral_eq_zero_iff_of_nonneg h₀ hf).mp
  have hn := integral_nonneg (μ := surface) h₀
  by_contra he
  exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left (lt_of_le_of_ne hn (Ne.symm he))
    (by linarith only [hk]))

end SeedCore.V5.B6Fock

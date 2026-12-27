import SeedCore.V5.Optics.B5ShapiroFixed
import SeedCore.V5.Optics.B5ShapiroPhysical

/-!
Pełne pole i pierwsza wariacja tego samego pomiaru. Rozdzielamy
błąd zagęszczania od reszty nieliniowej zależnej od masy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_DiscreteOpticalInvariants
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder

variable {γ GM b L dt Ω : ℝ}

theorem full_kernel_gt_weak (hγ : -1 < γ) (h₃ : γ ≤ 3) (hm : 0 < GM) (hb : 2 * GM < b)
    (x : ℝ) : shapiroIntegrand γ GM b x < shapiroFullIntegrand γ GM b x := by
  let Φ := -GM / √(x ^ 2 + b ^ 2)
  have hb' : 0 < b := by linarith
  have hp : Φ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hg : 0 < 1 + γ := by linarith
  have hv : 0 < 3 - γ - 2 * (1 + γ) * Φ :=
    sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) hp) (by linarith))
  obtain ⟨hd, hn, ho⟩ := radial_regular hγ.le hm.le hb x
  have he : 0 < opticalIndex γ Φ ^ 2 - (1 - (1 + γ) * Φ) ^ 2 := by
    rw [opticalIndex_sq_sub_linear_sq hd hn.le]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hp.ne) hg) hv) hd
  have hu : 1 - (1 + γ) * Φ < opticalIndex γ Φ := by
    change 0 < opticalIndex γ Φ at ho
    nlinarith
  change _ < opticalIndex γ Φ - 1
  rw [show shapiroIntegrand γ GM b x = -(1 + γ) * Φ by unfold shapiroIntegrand Φ; ring]
  linarith

theorem full_integral_gt_weak (hγ : -1 < γ) (h₃ : γ ≤ 3) (hm : 0 < GM) (hb : 2 * GM < b)
    (hL : 0 < L) : shapiroIntegral γ GM b L < shapiroFullIntegral γ GM b L := by
  have hb' : 0 < b := by linarith
  have hc : Continuous (shapiroIntegrand γ GM b) :=
    continuous_iff_continuousAt.mpr (fun x => (kernel_derivative γ GM hb' x).continuousAt)
  have hh := full_kernel_gt_weak hγ h₃ hm hb
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith : -L < L) hc.continuousOn
    (full_kernel_smooth hγ.le hm.le hb).continuous.continuousOn (fun x _ => (hh x).le)
    ⟨0, ⟨by linarith, hL.le⟩, hh 0⟩

/-- Dla standardowego zakresu parametrów pełny pomiar 3D jest
ostatecznie większy od pierwszej wariacji pomiaru na tej samej siatce. -/
theorem observed_full_gt_linear (hγ : 0 ≤ γ) (h₃ : γ ≤ 3) (hm : 0 < GM)
    (hb : 2 * GM < b) (hL : 0 < L) (hd : dt ≠ 0) (ho : Ω ≠ 0) (j : ℕ → ℕ) :
    ∀ᶠ N in atTop, 0 < physicalDelay γ GM b L dt Ω (j N) N ∧
      physicalDelay γ GM b L dt Ω (j N) N < centeredFullDelay γ GM b L dt Ω (j N) N := by
  have hb' : 0 < b := by linarith
  have hg : -1 < γ := by linarith
  have ha := physical_delay_limit hd ho γ GM hb' hL j
  have hu := (full_delay_fixed hg.le hm.le hb hL hd ho j).1
  exact (ha.eventually (lt_mem_nhds (shapiroIntegral_pos hγ hm hb' hL))).and
    (ha.eventually_lt hu (full_integral_gt_weak hg h₃ hm hb hL))

/-- Przy 4 GM ≤ b stosujemy bezpośrednio całkową resztę SEED.
C zależy od parametrów metryki i ograniczeń częstości oraz kroku. -/
theorem full_delay_log_error (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 0 < b) (hw : 4 * GM ≤ b)
    (hL : 0 < L) (D : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ dt Ω : ℝ, dt ≠ 0 → |dt| ≤ D →
      Ω ≠ 0 → |Ω| ≤ P → ∀ j : ℕ,
      |centeredFullDelay γ GM b L dt Ω j N -
        2 * (1 + γ) * GM * log ((L + √(L ^ 2 + b ^ 2)) / b)| ≤
        C / (N : ℝ) ^ 2 + (1 + γ) * (|3 - γ| + (1 + γ) / 2) * π * GM ^ 2 / b := by
  obtain ⟨C, hC, hc⟩ := full_delay_uniform hγ hm (by linarith : 2 * GM < b) hL D hP
  have hu := shapiroFull_sub_weak_abs_le hγ hm hb hw hL.le
  rw [shapiroIntegral_exact γ GM hb] at hu
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc] with N hn
  intro dt Ω hd ht ho hp j
  have hh := (hn dt Ω hd ht ho hp j).1
  exact (abs_sub_le _ (shapiroFullIntegral γ GM b L) _).trans (add_le_add hh hu)

end SeedCore.V5.B5Shapiro

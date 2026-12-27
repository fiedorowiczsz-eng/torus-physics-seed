import SeedCore.V5.Fock.B6FockSurface
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# B6.3. Normalizacja i pomocnicza całka radialna

Suma wierszy jądra dla punktów antypodycznych prowadzi do profilu,
który po włączeniu czynnika r² ma prostą pierwotną 2 arctan r.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric MeasureTheory Real
open scoped ENNReal

theorem surface_area : surface.real univ = 2 * π ^ 2 := by
  rw [surface, Measure.toSphere_real_apply_univ, Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (k := 2) finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (show 0 ≤ π ^ 2 / 2 by positivity)]
  ring

def pairProfile (r : ℝ) : ℝ := 2 * ((r ^ 2)⁻¹ + 1) / (1 + r ^ 2) ^ 2

theorem pair_weight {r : ℝ} (hr : 0 < r) : r ^ 2 • pairProfile r = 2 * (1 + r ^ 2)⁻¹ := by
  rw [pairProfile, smul_eq_mul]
  field_simp

theorem pair_radial_integrable : Integrable (fun p : P => pairProfile ‖p‖) volume := by
  rw [integrable_fun_norm_addHaar _ (f := pairProfile), finrank_euclideanSpace_fin]
  have h : IntegrableOn (fun r : ℝ => 2 * (1 + r ^ 2)⁻¹) (Ioi 0) volume :=
    (integrable_inv_one_add_sq.const_mul 2).integrableOn
  exact (integrableOn_congr_fun (fun _ hr => pair_weight hr) measurableSet_Ioi).mpr h

set_option maxHeartbeats 400000 in
theorem pair_radial_integral : (∫ p : P, pairProfile ‖p‖) = 4 * π ^ 2 := by
  have he : (∫ r in Ioi (0 : ℝ), r ^ 2 • pairProfile r) = π := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), 2 * (1 + r ^ 2)⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioi (fun _ hr => pair_weight hr)
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_inv_one_add_sq, arctan_zero]
        ring
  have hb : (volume : Measure P).real (ball 0 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
      one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [integral_fun_norm_addHaar _ pairProfile, finrank_euclideanSpace_fin, hb,
    show (3 : ℕ) - 1 = 2 from rfl, he, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end SeedCore.V5.B6Fock

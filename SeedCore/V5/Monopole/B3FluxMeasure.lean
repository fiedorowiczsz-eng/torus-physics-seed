import SeedCore.V5.Monopole.B3FluxJacobian

/-!
# Miara kąta bryłowego SEED w zmiennych θ, φ

Przenosimy funkcję kątową na promienie w kuli. Z jednej strony całka jest
obliczana za pomocą miary `solidAngle`, z drugiej przez jakobian w prostokącie.
Równość objętości eliminuje szew współrzędnych z dokładnością do zbioru miary zero.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

namespace Polar

private def split : Space ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private theorem split_preserving : MeasurePreserving split volume volume := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)).comp he

private theorem radial_integral : (∫ r in Set.Ioo (0 : ℝ) 1, r ^ 2) = 1 / 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

theorem integral_box (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    (∫ p in box, p 0 ^ 2 * g (p 1, p 2)) =
      (1 / 3) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), g (θ, φ) := by
  let S := Set.Ioo 0 π ×ˢ Set.Ioo 0 (2 * π)
  have hi : IntegrableOn g S (volume.prod volume) :=
    (hg.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := π)).prod (isCompact_Icc (a := 0) (b := 2 * π)))).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have he := split_preserving.setIntegral_preimage_emb split.measurableEmbedding
    (fun z : ℝ × (ℝ × ℝ) => z.1 ^ 2 * g z.2) (Set.Ioo 0 1 ×ˢ S)
  change (∫ p in box, p 0 ^ 2 * g (p 1, p 2)) =
    ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ S, z.1 ^ 2 * g z.2 ∂volume.prod volume at he
  rw [he, setIntegral_prod_mul (fun x : ℝ => x ^ 2) g, radial_integral]
  change (1 / 3) * (∫ t in Set.Ioo 0 π ×ˢ Set.Ioo 0 (2 * π), g t ∂volume.prod volume) = _
  rw [setIntegral_prod g hi]
  simp only [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le two_pi_pos.le,
    integral_Ioc_eq_integral_Ioo]

theorem image_ae_ball : coord '' box =ᵐ[volume] Metric.ball (0 : Space) 1 := by
  have hm := measurableSet_box.image_of_continuousOn_injOn
    differentiable_coord.continuous.continuousOn injOn_coord
  have hv : volume.real (coord '' box) = volume.real (Metric.ball (0 : Space) 1) := by
    have hc := integral_image (fun _ => 1)
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hc
    rw [hc, integral_box (fun t => sin t.1) (continuous_sin.comp continuous_fst),
      integral_sin_area, Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity :
      0 ≤ π * 4 / 3)]
    ring
  apply ae_eq_of_subset_of_measure_ge image_subset_ball _ hm.nullMeasurableSet measure_ball_ne_top
  exact ((ENNReal.toReal_le_toReal measure_ball_ne_top
    (measure_mono image_subset_ball |>.trans_lt measure_ball_lt_top).ne).mp hv.ge)

private def ray (f : Space → ℝ) (x : Space) := f (‖x‖⁻¹ • x)

private theorem ray_at {r : ℝ} (hr : 0 < r) {n : Space} (hn : ‖n‖ = 1) (f : Space → ℝ) :
    ray f (r • n) = f n := by
  rw [ray, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hr,
    inv_smul_smul₀ hr.ne']

private theorem ray_integrable {f : Space → ℝ} (hf : ContinuousOn f (Metric.sphere 0 1)) :
    IntegrableOn (ray f) (Metric.ball 0 1) := by
  let s := Metric.ball (0 : Space) 1 \ {0}
  have hs : MeasurableSet s := measurableSet_ball.diff (measurableSet_singleton _)
  have he : s =ᵐ[volume] Metric.ball (0 : Space) 1 :=
    sdiff_null_ae_eq_self (measure_singleton _)
  have hne (x : Space) (hx : x ∈ s) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
  have hm : Set.MapsTo (fun x : Space => ‖x‖⁻¹ • x) s (Metric.sphere 0 1) := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hne x hx)]
  have hc : ContinuousOn (ray f) s :=
    hf.comp ((continuous_norm.continuousOn.inv₀ hne).smul continuousOn_id) hm
  obtain ⟨C, hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hf
  have hi : IntegrableOn (fun _ : Space => C) s :=
    integrableOn_const (by rw [measure_congr he]; exact measure_ball_ne_top)
  apply (integrableOn_congr_set_ae he).mp
  apply Integrable.mono' hi (hc.aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem (μ := volume) hs] with x hx
  exact hC _ (hm hx)

private theorem ray_polar {f : Space → ℝ} (hf : ContinuousOn f (Metric.sphere 0 1)) :
    (∫ x in Metric.ball (0 : Space) 1, ray f x) =
      (1 / 3) * ∫ n : UnitSphere, f n ∂solidAngle := by
  rw [polar_ball zero_le_one (ray_integrable hf), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← radial_integral, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  unfold sphericalLayer
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun n => ray_at hr.1 (by simp) _)

private theorem ray_chart {f : Space → ℝ} (hf : ContinuousOn f (Metric.sphere 0 1)) :
    (∫ x in Metric.ball (0 : Space) 1, ray f x) =
      (1 / 3) * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), sin θ * f (sphere θ φ) := by
  have hc : Continuous (fun t : ℝ × ℝ => sin t.1 * f (sphere t.1 t.2)) :=
    (continuous_sin.comp continuous_fst).mul (hf.comp_continuous continuous_sphere
      (fun t => by rw [Metric.mem_sphere, dist_zero_right]; exact norm_sphere _ _))
  rw [← setIntegral_congr_set image_ae_ball, integral_image, ← integral_box _ hc]
  apply setIntegral_congr_fun measurableSet_box
  intro p hp
  dsimp only [coord]
  rw [ray_at hp.1.1 (norm_sphere _ _), mul_assoc]

end Polar

/-- Rzeczywista miara `volume.toSphere` z rdzenia, dla każdej funkcji ciągłej
na sferze. Nie zakładamy symetrii ani przedłużenia ciągłego w zerze. -/
theorem solidAngle_param {f : Space → ℝ} (hf : ContinuousOn f (Metric.sphere 0 1)) :
    (∫ n : UnitSphere, f n ∂solidAngle) =
      ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), sin θ * f (sphere θ φ) := by
  exact mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0)
    ((Polar.ray_polar hf).symm.trans (Polar.ray_chart hf))

/-- Postać współrzędnościowa strumienia dowolnego ciągłego prądu. -/
theorem sphereCurrent_param {J : Fin 3 → Space → ℝ} (hJ : ∀ i, Continuous (J i)) (R : ℝ) :
    sphereCurrent J R = R ^ 2 * ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      sin θ * ∑ i : Fin 3, sphere θ φ i * J i (R • sphere θ φ) := by
  have hc : Continuous (fun n : Space => ∑ i : Fin 3, n i * J i (R • n)) := by fun_prop
  exact congrArg (fun y => R ^ 2 * y) (solidAngle_param hc.continuousOn)

end SeedCore.V5.B3Flux

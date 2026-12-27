import SeedCore.V5.Monopole.B3FluxAlgebra
import SeedCore.V5.Monopole.B3FluxSphere
import SeedCore.V5.Monopole.B3FluxFinite

/-!
# Jeż z rzeczywistym polem Higgsa i skalowaną koneksją

Dla wszystkich współczynników c pole Higgsa jest tym samym analitycznym
polem co w monopolu. Również gradient kowariantny dąży do zera dla każdego c.
Służy to zarówno weryfikacji warunków na monopolu, jak i badaniu ich ostrości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail
open SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Koneksja c A oraz niezmieniony Higgs jeża. -/
def family (c : ℝ) : SpatialFields := ⟨fun i x => c • connectionVector i x, higgsVector⟩

theorem family_one : family 1 = monopole := by
  simp [family, monopole]

theorem family_analytic (c : ℝ) :
    (∀ i x, AnalyticAt ℝ ((family c).gauge i) x) ∧
    (∀ x, AnalyticAt ℝ (family c).higgs x) :=
  ⟨fun i x => analyticAt_const.fun_smul (connectionVector_analytic i x), higgsVector_analytic⟩

theorem family_regular (c : ℝ) : RegularFields (family c) :=
  ⟨fun i => contDiff_iff_contDiffAt.mpr fun x => ((family_analytic c).1 i x).contDiffAt,
    monopole_regular.2⟩

theorem higgsVector_norm (x : Space) : ‖higgsVector x‖ = bpsH ‖x‖ := higgs_vector_norm x

theorem family_vacuum (c : ℝ) : Vacuum (family c) := by
  have ht := bpsH_atTop.comp (tendsto_norm_cocompact_atTop (E := Space))
  exact ht.congr (fun x => (higgsVector_norm x).symm)

theorem monopole_vacuum : Vacuum monopole := family_one ▸ family_vacuum 1

/-- Zgodność z macierzą Pauliego w module jeża. -/
theorem monopole_unit_pauli (x : Space) :
    pauli (unitHiggs monopole x) = ‖hedgehog x‖⁻¹ • hedgehog x := by
  simp only [unitHiggs, monopole, hedgehog_pauli_vector, pauli_norm, map_smul]

theorem higgsVector_ray {n : Space} (hn : ‖n‖ = 1) (r : ℝ) :
    higgsVector (r • n) = bpsH r • n := by
  rw [higgsVector, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
    smul_smul, mul_comm, ← bpsH_factor]

theorem family_direction (c : ℝ) {R : ℝ} (hR : 0 < R) : direction (family c) R = sphere := by
  funext θ φ
  have hh := (profiles_bounds hR).1.1
  simp only [direction, unitHiggs, family, higgsVector_ray (norm_sphere θ φ),
    norm_smul, Real.norm_eq_abs, abs_of_pos hh, norm_sphere, mul_one, inv_smul_smul₀ hh.ne']

theorem family_degree (c : ℝ) {R : ℝ} (hR : 0 < R) : sphereDegree (family c) R = 1 := by
  rw [sphereDegree, family_direction c hR, degree_sphere]

theorem monopole_direction {R : ℝ} (hR : 0 < R) : direction monopole R = sphere := by
  rw [← family_one, family_direction 1 hR]

theorem monopole_degree {R : ℝ} (hR : 0 < R) : sphereDegree monopole R = 1 := by
  rw [sphereDegree, monopole_direction hR, degree_sphere]

private theorem density_tendsto_zero : Tendsto volumeDensity atTop (𝓝 0) := by
  have ht := volumeDensity_atTop.div_atTop
    (tendsto_pow_atTop (α := ℝ) (n := 4) (by decide))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 4 hr.ne')]

/-- Zanik każdej składowej gradientu kowariantnego monopola. -/
theorem monopole_gradient_decay (i : Fin 3) :
    Tendsto (spatialGradient monopole i) (cocompact Space) (𝓝 0) := by
  have ht := (density_tendsto_zero.comp (tendsto_norm_cocompact_atTop (E := Space))).sqrt
  rw [Real.sqrt_zero] at ht
  apply squeeze_zero_norm _ ht
  intro x
  change ‖covariantVector i x‖ ≤ √(volumeDensity ‖x‖)
  rw [← covariantVector_norm_sq]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖covariantVector j x‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ _))

theorem connection_norm_bound (i : Fin 3) {x : Space} (hx : 0 < ‖x‖) :
    ‖connectionVector i x‖ ≤ ‖x‖⁻¹ := by
  obtain ⟨hw, hu⟩ := bpsW_bounds hx
  have h₁ : 0 ≤ (1 - bpsW ‖x‖) / ‖x‖ ^ 2 :=
    div_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
  have he : ‖axis i‖ = 1 := by simp [axis, EuclideanSpace.single]
  have h₂ := norm_adjCross_le x (axis i)
  rw [he, mul_one] at h₂
  rw [connectionVector_radial i (norm_pos_iff.mp hx), norm_smul, Real.norm_eq_abs, abs_of_nonneg h₁]
  calc
    _ ≤ ((1 - bpsW ‖x‖) / ‖x‖ ^ 2) * ‖x‖ := mul_le_mul_of_nonneg_left h₂ h₁
    _ ≤ (1 / ‖x‖ ^ 2) * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_self _ hw.le) (sq_nonneg _)) hx.le
    _ = _ := by field_simp

theorem connection_decay (i : Fin 3) :
    Tendsto (connectionVector i) (cocompact Space) (𝓝 0) := by
  have hn := tendsto_norm_cocompact_atTop (E := Space)
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp hn)
  filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  exact connection_norm_bound i hx

theorem adjCross_smul_left (a b : Space) (r : ℝ) :
    adjCross (r • a) b = r • adjCross a b := by
  ext i
  fin_cases i <;> simp [adjCross] <;> ring

private theorem family_gradient (c : ℝ) (i : Fin 3) (x : Space) :
    spatialGradient (family c) i x = spatialGradient monopole i x +
      (1 - c) • adjCross (connectionVector i x) (higgsVector x) := by
  simp only [spatialGradient, family, monopole, adjCross_smul_left, sub_smul, one_smul]
  abel

theorem family_gradient_decay (c : ℝ) (i : Fin 3) :
    Tendsto (spatialGradient (family c) i) (cocompact Space) (𝓝 0) := by
  have hh : Tendsto (fun x => ‖higgsVector x‖) (cocompact Space) (𝓝 1) := monopole_vacuum
  have ht := (connection_decay i).norm.mul hh
  rw [norm_zero, zero_mul] at ht
  have hc : Tendsto (fun x => adjCross (connectionVector i x) (higgsVector x))
      (cocompact Space) (𝓝 0) := squeeze_zero_norm (fun x => norm_adjCross_le _ _) ht
  have hd := (monopole_gradient_decay i).add (hc.const_smul (1 - c))
  rw [smul_zero, add_zero] at hd
  exact hd.congr (fun x => (family_gradient c i x).symm)

end SeedCore.V5.B3Flux

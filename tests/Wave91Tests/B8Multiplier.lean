import SeedCore.V5.Green.B8Bias
import SeedCore.V5.Green.B8GridTrace

/-! Sharp constants and the difference between strong and uniform limits. -/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8MultiplierTests
open SeedCore.V5.B8Multiplier

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)
open B8Green MeasureTheory UnitAddTorus Filter Topology Real

local instance measure_B8Multiplier_tests : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Multiplier_tests : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem kernel (u : KernelSpace) :
    leading u = 0 ↔ ∀ k : Wave, k ≠ 0 → F u k = 0 := by
  constructor
  · intro hu k hk
    have hh := leading_spec u k
    rw [hu,map_zero,lp.coeFn_zero,Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left
      (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by norm_num) (bias_bounds hk).1).ne')
  · intro hu
    apply F.injective
    refine lp.ext (funext fun k => ?_)
    rw [leading_spec,map_zero,lp.coeFn_zero,Pi.zero_apply]
    by_cases hk : k = 0
    · simp [hk,bias,eigen_zero]
    rw [hu k hk,mul_zero]

theorem leading_test (k : Wave) (hk : k ≠ 0) :
    ∃ u : KernelSpace, ‖u‖ = 1 ∧ F u 0 = 0 ∧ ‖leading u‖ = bias k := by
  let v : H := lp.single 2 k 1
  let u := F.symm v
  have he : F u = v := F.apply_symm_apply v
  have hn : ‖u‖ = 1 := by
    rw [← F.norm_map,he]
    simp [v,lp.norm_single (by norm_num : (0:ENNReal) < 2)]
  have hh : leading u = (bias k:ℂ) • u := by
    apply F.injective
    refine lp.ext (funext fun j => ?_)
    rw [leading_spec,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hj : j = k
    · rw [hj]
    rw [he,show v j = 0 from lp.single_apply_ne _ _ _ hj,mul_zero,mul_zero]
  refine ⟨u,hn,?_,?_⟩
  · rw [he]
    exact lp.single_apply_ne _ _ _ (Ne.symm hk)
  rw [hh,norm_smul,hn,mul_one,Complex.norm_real]
  exact Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/36).trans (bias_bounds hk).1)

theorem both_extrema :
    ∀ c ∈ ({1/36,1/12} : Set ℝ), ∃ u : KernelSpace, ‖u‖ = 1 ∧ F u 0 = 0 ∧
      Tendsto (fun N => ‖projected N u - continuum u‖ / spacing N ^ 2) atTop (𝓝 c) := by
  rintro c hc
  have ⟨k,hk,hb⟩ : ∃ k : Wave, k ≠ 0 ∧ bias k = c := by
    rcases (show c = 1/36 ∨ c = 1/12 from hc) with rfl | rfl
    · refine ⟨![1,1,1],by decide,?_⟩
      have hp := Real.pi_pos
      simp [bias,quartic,eigen,radiusSq,momentum,Fin.sum_univ_three]
      field_simp
      ring
    exact ⟨axial 1,by decide,axial_bias (by norm_num)⟩
  obtain ⟨u,hu,hz,he⟩ := leading_test k hk
  exact ⟨u,hu,hz,by rw [← hb,← he]; exact sharp_limit u⟩

theorem no_uniform_limit : ¬∃ A : B8Multiplier.Op, Tendsto normalized atTop (𝓝 A) := by
  rintro ⟨A,hA⟩
  have he : A = leading := ContinuousLinearMap.ext fun u =>
    tendsto_nhds_unique (((show Continuous (fun S : B8Multiplier.Op => S u) from
      continuous_id.clm_apply continuous_const).tendsto A).comp hA) (strong u)
  exact not_norm (he ▸ hA)

end SeedCore.V5.B8MultiplierTests

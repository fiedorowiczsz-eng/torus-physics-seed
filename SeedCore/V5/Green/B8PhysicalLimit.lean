import SeedCore.V5.Green.B8PhysicalPower
import SeedCore.V5.Green.B8PhysicalBound

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open scoped ENNReal
open Metric

variable {R : ℝ} {p : ℝ≥0∞}

/-- No rate or lower cutoff relates the two limits. -/
structure Refinement (N : ℕ → ℕ) (h : ℕ → ℝ) : Prop where
  mesh : Tendsto h atTop (𝓝[>] 0)
  sides : Tendsto (fun j => (((N j+1:ℕ):ℝ)*h j)) atTop atTop

variable {N : ℕ → ℕ} {h : ℕ → ℝ}

theorem pointwise (H : Refinement N h) {x : X} (hx : x ≠ 0) :
    Tendsto (fun j => cell (N j) (h j) x) atTop (𝓝 (coulomb x)) := by
  have hn : (fun i => x i) ≠ (0 : Freq) := by
    intro he
    exact hx (by ext i; exact congrFun he i)
  rw [coulomb,← euclidean]
  exact lapGreen_joint_continuum_real hn N h H.mesh H.sides

theorem dominated (H : Refinement N h) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ x : X, ‖x‖ ≤ R → x ≠ 0 →
      ‖cell (N j) (h j) x - coulomb x‖ ≤ majorant * ‖x‖⁻¹ := by
  filter_upwards [H.mesh.eventually self_mem_nhdsWithin,
    (H.mesh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one),
    H.sides.eventually (eventually_ge_atTop (2*(R+1))),
    H.sides.eventually (eventually_ge_atTop 4)] with j h₁ h₂ h₃ h₄
  intro x hx hn
  rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr hn)]
  exact point_bound (mem_Ioi.mp h₁) h₂.le hx h₃
    (h₄.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂.le))

theorem local_power (H : Refinement N h) (hR : 0 < R) {p : ℝ} (hp : 0 < p) (hu : p < 3) :
    Tendsto (fun j => ∫ x in ball (0 : X) R, ‖cell (N j) (h j) x - coulomb x‖ ^ p)
      atTop (𝓝 0) := by
  have hm : Measurable coulomb := by unfold coulomb; fun_prop
  have hz : ∀ᵐ x : X ∂volume, x ≠ 0 := by simp [ae_iff]
  have hi := ((power_iff hR p).mpr hu).const_mul (majorant ^ p)
  have ht : Tendsto (fun j => ∫ x in ball (0 : X) R, ‖cell (N j) (h j) x - coulomb x‖ ^ p)
      atTop (𝓝 (∫ _ : X in ball 0 R, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun j => ?_) ?_ hi ?_
    · exact (((cell_measurable _ _).sub hm).norm.pow_const p).aestronglyMeasurable
    · filter_upwards [dominated H R] with j hj
      filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : X)) (ε := R)),
        ae_restrict_of_ae hz] with x hx hn
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine (Real.rpow_le_rpow (norm_nonneg _) (hj x (mem_ball_zero_iff.mp hx).le hn) hp.le).trans_eq ?_
      rw [Real.mul_rpow majorant_pos.le (by positivity),Real.inv_rpow (norm_nonneg _),
        Real.rpow_neg (norm_nonneg _)]
    · filter_upwards [ae_restrict_of_ae hz] with x hx
      exact (tendsto_iff_norm_sub_tendsto_zero.mp (pointwise H hx)).rpow_const_nhds_zero hp
  simpa only [integral_zero] using ht

theorem local_Lp (H : Refinement N h) (hR : 0 < R) (hp : p ≠ 0) (hf : p ≠ ∞)
    (hu : p.toReal < 3) :
    Tendsto (fun j => eLpNorm (cell (N j) (h j) - coulomb) p
      (volume.restrict (ball 0 R))) atTop (𝓝 0) := by
  have hq := ENNReal.toReal_pos hp hf
  have he := ENNReal.tendsto_ofReal
    ((local_power H hR hq hu).rpow_const_nhds_zero (inv_pos.mpr hq))
  rw [ENNReal.ofReal_zero] at he
  refine he.congr fun j => ?_
  exact (MemLp.eLpNorm_eq_integral_rpow_norm hp hf
    ((cell_mem _ _ R p).sub ((coulomb_mem hR hp hf).mpr hu))).symm

end SeedCore.V5.B8PhysicalGreen

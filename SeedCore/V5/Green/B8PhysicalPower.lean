import SeedCore.V5.Green.B8PhysicalGreen

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open scoped ENNReal
open Metric

variable {R : ℝ} {p : ℝ≥0∞}

theorem cell_mem (N : ℕ) (h R : ℝ) (p : ℝ≥0∞) :
    MemLp (cell N h) p (volume.restrict (ball 0 R)) := by
  let f : Grid (N+1) → ℝ := fun z => ‖lapGreen (n := cube (N+1)) (charge (N+1)) z / h‖
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  have : IsFiniteMeasure (volume.restrict (ball (0 : X) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact MemLp.of_bound (cell_measurable N h).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC (mem_range_self (f := f)
      (wrap (N+1) (siteAt h fun i => x i))))

theorem power_iff (hR : 0 < R) (q : ℝ) :
    IntegrableOn (fun x : X => ‖x‖ ^ (-q)) (ball 0 R) ↔ q < 3 := by
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  constructor
  · intro h
    have hr := (integrableOn_fun_norm_addHaar volume (f := fun t => t ^ (-q))).mp h
    have hi : IntegrableOn (fun t : ℝ => t ^ (2 - q)) (Ioo 0 R) := by
      refine hr.congr_fun ?_ measurableSet_Ioo
      intro t ht
      simp only [hd, show 3 - 1 = (2 : ℕ) by decide, smul_eq_mul, ← Real.rpow_two,
        ← Real.rpow_add ht.1, sub_eq_add_neg]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR] at hi
    linarith
  · intro h
    refine integrableOn_ball_of_norm_le_rpow (by rw [hd]; norm_num)
      (α := q) (C := 1) (by rw [hd,Nat.cast_ofNat];exact h) ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),one_mul]
    · exact (measurable_id.norm.pow_const _).aestronglyMeasurable

theorem coulomb_mem (hR : 0 < R) (hp : p ≠ 0) (hf : p ≠ ∞) :
    MemLp coulomb p (volume.restrict (ball 0 R)) ↔ p.toReal < 3 := by
  have hm : Measurable coulomb := by unfold coulomb; fun_prop
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hp hf]
  have he (x : X) : ‖coulomb x‖ ^ p.toReal =
      ((4*π)⁻¹ : ℝ) ^ p.toReal * ‖x‖ ^ (-p.toReal) := by
    rw [coulomb,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div,mul_inv,
      Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow (norm_nonneg _),
      Real.rpow_neg (norm_nonneg _)]
  simp_rw [he]
  have hc : ((4*π)⁻¹ : ℝ) ^ p.toReal ≠ 0 := by positivity
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) (fun x : X => ‖x‖^(-p.toReal))).trans (power_iff hR _)

theorem error_top (hR : 0 < R) (N : ℕ) (h : ℝ) (hp : p ≠ 0) (hf : p ≠ ∞)
    (hu : 3 ≤ p.toReal) :
    eLpNorm (cell N h - coulomb) p (volume.restrict (ball 0 R)) = ∞ := by
  by_contra hn
  have he : MemLp (cell N h - coulomb) p (volume.restrict (ball 0 R)) :=
    memLp_iff.mpr (lt_top_iff_ne_top.mpr hn)
  have hc := (cell_mem N h R p).sub he
  rw [sub_sub_cancel] at hc
  exact hu.not_gt ((coulomb_mem hR hp hf).mp hc)

end SeedCore.V5.B8PhysicalGreen

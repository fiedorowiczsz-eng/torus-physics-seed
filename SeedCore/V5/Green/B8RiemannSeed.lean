import SeedCore.V5.Green.B8RiemannTorus
import SeedCore.L5_CoulombAndGreen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pointwise thermodynamic limit for the canonical SEED operator

On a periodic cube the point charge has to be neutralized before applying
lapGreen. The period is the number of sites per axis, the spacing stays one.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L4_DiracMaxwellBridge SeedCore.L5_CoulombAndGreen

abbrev cube (N : ℕ) : Fin 3 → ℕ := fun _ => N

variable {N : ℕ} [NeZero N]

theorem after_eq (y : Grid N) (i : Fin 3) :
    after (n := cube N) i y = y + wrap N (axis i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [after, wrap_axis]
  · simp [after, wrap_axis, h]

theorem before_eq (y : Grid N) (i : Fin 3) :
    before (n := cube N) i y = y - wrap N (axis i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [before, wrap_axis]
  · simp [before, wrap_axis, h]

theorem lap_eq_re_stencil (f : Grid N → ℂ) (y : Grid N) :
    lap (n := cube N) (fun z => (f z).re) y = (stencil f y).re := by
  rw [lap, divergence, stencil, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diff, electro, after_eq, before_eq, sub_add_cancel, Complex.sub_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem character_eq_planeWave (k y : Grid N) :
    character k y = planeWave (n := cube N) (indices k) y := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := wrap_apply (N := N) (indices k) i
  rw [wrap_indices] at h
  change ZMod.stdAddChar (ZMod.finEquiv N (k i) * ZMod.finEquiv N (y i)) =
    ZMod.stdAddChar ((indices k i : ZMod N) * ZMod.finEquiv N (y i))
  rw [h]

theorem lap_torusGreen (N : ℕ) [NeZero N] :
    lap (n := cube N) (fun y => (torusGreen N y).re) = charge N := by
  funext y
  rw [lap_eq_re_stencil, torusGreen_poisson, Complex.ofReal_re]

theorem charge_neutral (N : ℕ) [NeZero N] : ∑ y, charge N y = 0 := by
  rw [← lap_torusGreen]
  exact lap_sum_zero _

theorem lapGreen_eq_torusGreen (N : ℕ) [NeZero N] :
    lapGreen (n := cube N) (charge N) = fun y => (torusGreen N y).re := by
  apply Eq.symm
  refine lapGreen_unique ?_ (lap_torusGreen N)
  rw [← Complex.re_sum, torusGreen_mean, Complex.zero_re]

theorem lapGreen_fourier_point (y : Grid N) :
    (lapGreen (n := cube N) (charge N) y : ℂ) = (1 / (N : ℂ) ^ 3) *
      ∑ k ∈ (Finset.univ : Finset (Grid N)).erase 0,
        planeWave (n := cube N) (indices k) y / (eigenvalue k : ℂ) := by
  rw [lapGreen_eq_torusGreen, torusGreen_real, torusGreen]
  simp only [character_eq_planeWave]

theorem lapGreen_eq_fourierSum (N : ℕ) [NeZero N] (x : Site) :
    (lapGreen (n := cube N) (charge N) (wrap N x) : ℂ) = fourierSum N x := by
  rw [lapGreen_eq_torusGreen, torusGreen_real, torusGreen_wrap]

/-- Fixed lattice point, growing periodic box, unit spacing. -/
theorem lapGreen_infinite_volume (x : Site) :
    Tendsto (fun n : ℕ =>
      (lapGreen (n := cube (n + 1)) (charge (n + 1)) (wrap (n + 1) x) : ℂ))
      atTop (𝓝 (infiniteGreen x)) := by
  simpa only [lapGreen_eq_torusGreen, torusGreen_real] using torusGreen_tendsto x

theorem lapGreen_infinite_volume_real (x : Site) :
    Tendsto (fun n : ℕ => lapGreen (n := cube (n + 1)) (charge (n + 1)) (wrap (n + 1) x))
      atTop (𝓝 (infiniteGreen x).re) := by
  simpa only [lapGreen_eq_torusGreen, Function.comp_def] using
    (Complex.continuous_re.tendsto _).comp (torusGreen_tendsto x)

/-- Non-neutral datum. SEED returns the zero field on it. -/
def barePoint (N : ℕ) [NeZero N] (y : Grid N) : ℝ := if y = 0 then 1 else 0

theorem lapGreen_barePoint (N : ℕ) [NeZero N] :
    lapGreen (n := cube N) (barePoint N) = 0 := by
  have hh : (∑ y, barePoint N y) = 1 := by simp [barePoint]
  unfold lapGreen
  exact dite_eq_right (ne_of_eq_of_ne hh one_ne_zero)

theorem infiniteGreen_origin_lower : 1 / 12 ≤ (infiniteGreen 0).re := by
  calc
    (1 / 12 : ℝ) = ∫ _ in zone, (1 / 12 : ℝ) := by
      rw [setIntegral_const, measureReal_def, zone_volume]
      simp
    _ ≤ ∫ ξ in zone, ‖mode 0 ξ‖ := by
      refine integral_mono_ae (integrableOn_const (by rw [zone_volume]; simp))
        (Integrable.norm (mode_integrable 0)) ?_
      filter_upwards [ae_zone_nonzero] with ξ h
      rw [mode_norm]
      refine one_div_le_one_div_of_le (symbol_pos h.1 h.2) ?_
      calc
        symbol ξ ≤ ∑ _ : Fin 3, (4 : ℝ) :=
          Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (by norm_num)
            (Real.sin_sq_le_one _)
        _ = 12 := by norm_num
    _ = ∫ ξ in zone, (mode 0 ξ).re := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      change ‖mode 0 ξ‖ = (mode 0 ξ).re
      rw [mode_norm, mode, Complex.div_ofReal_re]
      simp [wave]
    _ = (infiniteGreen 0).re := integral_re (mode_integrable 0)

/-- Applying the operator to a bare point source would give a false limit. -/
theorem barePoint_limit_false :
    ¬ Tendsto (fun n : ℕ => lapGreen (n := cube (n + 1)) (barePoint (n + 1)) 0)
      atTop (𝓝 (infiniteGreen 0).re) := by
  intro h
  simp only [lapGreen_barePoint, Pi.zero_apply] at h
  have hh : (infiniteGreen 0).re = 0 := tendsto_nhds_unique h tendsto_const_nhds
  linarith [infiniteGreen_origin_lower]

end SeedCore.V5.B8Riemann

end

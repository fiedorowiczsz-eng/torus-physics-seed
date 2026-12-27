import SeedCore.V5.Green.B8RiemannAsymptotic
import SeedCore.V5.Green.B8RiemannSeed
import SeedCore.V5.Green.B8RiemannMaximum
import SeedCore.V5.Green.B8RiemannPower

/-!
# Continuum consequence after infinite volume

Take the thermodynamic limit at each fixed h first. Next reduce h to zero
while keeping a nonzero physical point fixed. Multiplying the Kronecker
source by h⁻³ and the inverse operator by h² gives the net factor h⁻¹.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

/-- Euclidean length in physical coordinates. -/
def physicalRadius (p : Freq) := Real.sqrt (∑ i, p i ^ 2)

/-- Lower coordinatewise lattice approximation, valid also for negative coordinates. -/
def siteAt (h : ℝ) (p : Freq) : Site := fun i => ⌊p i / h⌋

theorem physicalRadius_pos {p : Freq} (hp : p ≠ 0) : 0 < physicalRadius p := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
  exact Real.sqrt_pos.mpr <| (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun j => p j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem siteAt_error (p : Freq) {h : ℝ} (hh : 0 < h) (i : Fin 3) :
    |h * (siteAt h p i : ℝ) - p i| ≤ h := by
  have hl := (le_div_iff₀ hh).mp (Int.floor_le (p i / h))
  have hr := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (p i / h))
  unfold siteAt
  rw [abs_le]
  constructor <;> linarith

theorem siteAt_tendsto (p : Freq) (i : Fin 3) :
    Tendsto (fun h => h * (siteAt h p i : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (p i)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Real.norm_eq_abs]
  exact siteAt_error p (mem_Ioi.mp hh) i

theorem radius_siteAt_scaled (p : Freq) :
    Tendsto (fun h => h * radius (siteAt h p)) (𝓝[>] (0 : ℝ)) (𝓝 (physicalRadius p)) := by
  have ht : Tendsto (fun h => ∑ i, (h * (siteAt h p i : ℝ)) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i, p i ^ 2)) := by
    apply tendsto_finsetSum
    exact fun i _ => (siteAt_tendsto p i).pow _
  refine ((Real.continuous_sqrt.tendsto _).comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg h),
    Real.sqrt_sq (mem_Ioi.mp hh).le, radius]

theorem radius_siteAt_atTop {p : Freq} (hp : p ≠ 0) :
    Tendsto (fun h => radius (siteAt h p)) (𝓝[>] (0 : ℝ)) atTop := by
  refine ((radius_siteAt_scaled p).pos_mul_atTop (physicalRadius_pos hp)
    tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [mul_comm h, mul_assoc, mul_inv_cancel₀ (mem_Ioi.mp hh).ne', mul_one]

/-- Coulomb value at every fixed nonzero physical point on the infinite lattice. -/
theorem continuum_infiniteGreen {p : Freq} (hp : p ≠ 0) :
    Tendsto (fun h : ℝ => infiniteGreen (siteAt h p) / (h : ℂ)) (𝓝[>] 0)
      (𝓝 (1 / (4 * (π : ℂ) * physicalRadius p))) := by
  have hi : Tendsto (fun h => siteAt h p) (𝓝[>] (0 : ℝ)) (comap radius atTop) :=
    tendsto_comap_iff.mpr (radius_siteAt_atTop hp)
  have hc := (Complex.continuous_ofReal.tendsto _).comp (radius_siteAt_scaled p)
  have ht := (infiniteGreen_farField.comp hi).div hc
    (Complex.ofReal_ne_zero.mpr (physicalRadius_pos hp).ne')
  rw [div_div] at ht
  refine ht.congr' ?_
  filter_upwards [(radius_siteAt_atTop hp).eventually (eventually_gt_atTop 0),
    self_mem_nhdsWithin] with h hr hh
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  have hh' := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hh).ne'
  change (radius (siteAt h p) : ℂ) * infiniteGreen (siteAt h p) /
    (↑(h * radius (siteAt h p)) : ℂ) = infiniteGreen (siteAt h p) / h
  rw [Complex.ofReal_mul]
  field_simp

/-- The order of the limits is part of the statement. -/
theorem lapGreen_iterated_continuum {p : Freq} (hp : p ≠ 0) :
    Tendsto (fun h : ℝ => limUnder atTop (fun n : ℕ =>
      (lapGreen (n := cube (n + 1)) (charge (n + 1)) (wrap (n + 1) (siteAt h p)) : ℂ) / h))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (4 * (π : ℂ) * physicalRadius p))) := by
  refine (continuum_infiniteGreen hp).congr fun h => ?_
  exact ((lapGreen_infinite_volume (siteAt h p)).div_const (h : ℂ)).limUnder_eq.symm

/-!
## A simultaneous volume and spacing limit for point charges

This concerns space and volume only. It is distinct from a time-stepping
limit and from spatial refinement on a torus of fixed physical size.
-/

/-- The factor 1/h is the solution for a density scaled by 1/h³ and a
positive Laplacian scaled by 1/h². -/
theorem lapGreen_density (N : ℕ) [NeZero N] (h : ℝ) (y : Grid N) :
    lap (n := cube N) (fun z => lapGreen (n := cube N) (charge N) z / h) y / h ^ 2 =
      charge N y / h ^ 3 := by
  have he : (fun z => lapGreen (n := cube N) (charge N) z / h) =
      fun z => ((↑(h⁻¹) : ℂ) * torusGreen N z).re := by
    funext z
    rw [lapGreen_eq_torusGreen, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, div_eq_mul_inv, mul_comm]
  rw [he, lap_eq_re_stencil, stencil_const_mul, torusGreen_poisson, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- Exact finite Fourier formula in physical units. The reciprocal is
taken after scaling the symbol, and the prefactor is the reciprocal
physical volume. -/
theorem lapGreen_fourier_density {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (y : Grid N) :
    (lapGreen (n := cube N) (charge N) y : ℂ) / h =
      (1 / ((N : ℂ) * h) ^ 3) * ∑ k ∈ (Finset.univ : Finset (Grid N)).erase 0,
        SeedCore.L4_DiracMaxwellBridge.planeWave (n := cube N) (indices k) y /
          (↑(eigenvalue k / h ^ 2) : ℂ) := by
  rw [lapGreen_fourier_point, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  refine Finset.sum_congr rfl fun k hk => ?_
  have hEig := Complex.ofReal_ne_zero.mpr (eigenvalue_pos (Finset.mem_erase.mp hk).1).ne'
  rw [Complex.ofReal_div, Complex.ofReal_pow]
  field_simp

theorem lapGreen_uniform_error {N : ℕ} [NeZero N] {x : Site} (hn : (4 : ℝ) ≤ N)
    (hx : x ∈ box N) :
    |lapGreen (n := cube N) (charge N) (wrap N x) - (infiniteGreen x).re| ≤
      (2049 + 124 * π) / N := by
  have h := fourierSum_uniform_error_explicit hn hx
  rw [← lapGreen_eq_fourierSum, ← infiniteGreen_real, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

/-- Arbitrary moving sites, including changing directions. The side length
is not fixed here. Only r → ∞ and r/N → 0 are needed along growing boxes. -/
theorem fourierSum_moving_farField {ι : Type*} {l : Filter ι} (N : ι → ℕ) (x : ι → Site)
    (hn : Tendsto (fun n => (N n : ℝ)) l atTop)
    (hr : Tendsto (fun n => radius (x n)) l atTop)
    (hq : Tendsto (fun n => radius (x n) / (N n : ℝ)) l (𝓝 0)) :
    Tendsto (fun n => (radius (x n) : ℂ) * fourierSum (N n) (x n)) l
      (𝓝 (1 / (4 * (π : ℂ)))) := by
  have he := hq.mul_const volumeConstant
  rw [zero_mul] at he
  have hd : Tendsto (fun n => (radius (x n) : ℂ) * fourierSum (N n) (x n) -
      (radius (x n) : ℂ) * infiniteGreen (x n)) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [hn.eventually (eventually_ge_atTop 4),
      hq.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn' hq'
    have hp : (0 : ℝ) < N n := by linarith
    let : NeZero (N n) := ⟨(by exact_mod_cast hp : 0 < N n).ne'⟩
    have hb : x n ∈ box (N n) := by
      intro i
      refine (radius_coordinate _ i).trans ?_
      linarith [(div_lt_iff₀ hp).mp hq']
    have hr' : 0 ≤ radius (x n) := Real.sqrt_nonneg _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr']
    exact (mul_le_mul_of_nonneg_left (fourierSum_uniform_error hn' hb) hr').trans_eq (by ring)
  have ht := infiniteGreen_farField.comp (show Tendsto x l (comap radius atTop)
    from tendsto_comap_iff.mpr hr)
  simpa only [Function.comp_def, zero_add, sub_add_cancel] using hd.add ht

/-- Far-field asymptotic directly for the real SEED operator, with both
the observation radius and the number of sites per axis tending to infinity. -/
theorem lapGreen_moving_farField {ι : Type*} {l : Filter ι} (N : ι → ℕ) (x : ι → Site)
    (hn : Tendsto (fun n => (↑(N n + 1) : ℝ)) l atTop)
    (hr : Tendsto (fun n => radius (x n)) l atTop)
    (hq : Tendsto (fun n => radius (x n) / (↑(N n + 1) : ℝ)) l (𝓝 0)) :
    Tendsto (fun n => radius (x n) * lapGreen (n := cube (N n + 1)) (charge (N n + 1))
        (wrap (N n + 1) (x n))) l (𝓝 (1 / (4 * π))) := by
  have ht := fourierSum_moving_farField (fun n => N n + 1) x hn hr hq
  have hc : 1 / (4 * (π : ℂ)) = ↑(1 / (4 * π) : ℝ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hc] at ht
  simpa only [Function.comp_def, ← lapGreen_eq_fourierSum, ← Complex.ofReal_mul, Complex.ofReal_re]
    using (Complex.continuous_re.tendsto _).comp ht

/-- Simultaneous scaling at a nonzero limiting physical radius. No condition
on the direction of the observation point or relative growth rates. -/
theorem fourierSum_radius_continuum {ι : Type*} {l : Filter ι} {R : ℝ} (hR : 0 < R)
    (N : ι → ℕ) (h : ι → ℝ) (x : ι → Site) (hh : Tendsto h l (𝓝[>] 0))
    (hv : Tendsto (fun n => (N n : ℝ) * h n) l atTop)
    (hp : Tendsto (fun n => h n * radius (x n)) l (𝓝 R)) :
    Tendsto (fun n => fourierSum (N n) (x n) / (h n : ℂ)) l
      (𝓝 (1 / (4 * (π : ℂ) * R))) := by
  have hn : Tendsto (fun n => (N n : ℝ)) l atTop := by
    refine tendsto_atTop_mono' l ?_ hv
    filter_upwards [hh.mono_right nhdsWithin_le_nhds |>.eventually
      (gt_mem_nhds zero_lt_one)] with n hn
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hn.le
  have hr : Tendsto (fun n => radius (x n)) l atTop := by
    refine (hp.pos_mul_atTop hR (tendsto_inv_nhdsGT_zero.comp hh)).congr' ?_
    filter_upwards [hh.eventually self_mem_nhdsWithin] with n ht
    rw [Function.comp_apply, mul_comm (h n), mul_assoc, mul_inv_cancel₀ (mem_Ioi.mp ht).ne',
      mul_one]
  have hq : Tendsto (fun n => radius (x n) / (N n : ℝ)) l (𝓝 0) := by
    refine (hp.div_atTop hv).congr' ?_
    filter_upwards [hh.eventually self_mem_nhdsWithin] with n ht
    rw [mul_comm (h n), mul_div_mul_right _ _ (mem_Ioi.mp ht).ne']
  have hc := (Complex.continuous_ofReal.tendsto _).comp hp
  have ht := (fourierSum_moving_farField N x hn hr hq).div hc (Complex.ofReal_ne_zero.mpr hR.ne')
  rw [div_div] at ht
  refine ht.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0),
    hh.eventually self_mem_nhdsWithin] with n hr' hh'
  have hr0 := Complex.ofReal_ne_zero.mpr hr'.ne'
  have hh0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hh').ne'
  change (radius (x n) : ℂ) * fourierSum (N n) (x n) /
    (↑(h n * radius (x n)) : ℂ) = fourierSum (N n) (x n) / (h n : ℂ)
  rw [Complex.ofReal_mul]
  field_simp

theorem fourierSum_joint_continuum {p : Freq} (hp : p ≠ 0) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝[>] 0))
    (hv : Tendsto (fun n => (↑(N n + 1) : ℝ) * h n) atTop atTop) :
    Tendsto (fun n => fourierSum (N n + 1) (siteAt (h n) p) / (h n : ℂ)) atTop
      (𝓝 (1 / (4 * (π : ℂ) * physicalRadius p))) :=
  fourierSum_radius_continuum (physicalRadius_pos hp) (fun n => N n + 1) h
    (fun n => siteAt (h n) p) hh hv ((radius_siteAt_scaled p).comp hh)

/-- Simultaneous limit of the actual neutralized SEED point response. -/
theorem lapGreen_joint_continuum {p : Freq} (hp : p ≠ 0) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝[>] 0))
    (hv : Tendsto (fun n => (↑(N n + 1) : ℝ) * h n) atTop atTop) :
    Tendsto (fun n => (lapGreen (n := cube (N n + 1)) (charge (N n + 1))
        (wrap (N n + 1) (siteAt (h n) p)) : ℂ) / (h n : ℂ))
      atTop (𝓝 (1 / (4 * (π : ℂ) * physicalRadius p))) := by
  simp only [lapGreen_eq_fourierSum]
  exact fourierSum_joint_continuum hp N h hh hv

theorem lapGreen_joint_continuum_real {p : Freq} (hp : p ≠ 0) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝[>] 0))
    (hv : Tendsto (fun n => (↑(N n + 1) : ℝ) * h n) atTop atTop) :
    Tendsto (fun n => lapGreen (n := cube (N n + 1)) (charge (N n + 1))
        (wrap (N n + 1) (siteAt (h n) p)) / h n)
      atTop (𝓝 (1 / (4 * π * physicalRadius p))) := by
  have ht := lapGreen_joint_continuum hp N h hh hv
  have hc : 1 / (4 * (π : ℂ) * physicalRadius p) = ↑(1 / (4 * π * physicalRadius p) : ℝ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hc] at ht
  simpa only [Function.comp_def, ← Complex.ofReal_div, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp ht

/-- A unit physical displacement along an axis. -/
def unitPoint (i : Fin 3) : Freq := Pi.single i 1

theorem wrap_unit_period (N : ℕ) [NeZero N] (i : Fin 3) :
    wrap N (siteAt (1 / N) (unitPoint i)) = 0 := by
  funext j
  apply (ZMod.finEquiv N).injective
  rw [wrap_apply, Pi.zero_apply, map_zero]
  by_cases hj : j = i
  · subst j
    simp [siteAt, unitPoint]
  · simp [siteAt, unitPoint, hj]

/-- At fixed period one, the nonzero Euclidean point eᵢ coincides with the
source on the torus. The rescaled response diverges there. -/
theorem lapGreen_fixed_period_diverges (i : Fin 3) :
    Tendsto (fun n : ℕ =>
      lapGreen (n := cube (n + 1)) (charge (n + 1))
        (wrap (n + 1) (siteAt (1 / (↑(n + 1) : ℝ)) (unitPoint i))) / (1 / (↑(n + 1) : ℝ)))
      atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hp : 0 < (infiniteGreen 0).re := lt_of_lt_of_le (by norm_num) infiniteGreen_origin_lower
  simpa only [wrap_unit_period, div_div_eq_mul_div, div_one, wrap_zero] using
    (lapGreen_infinite_volume_real 0).pos_mul_atTop hp ht

end SeedCore.V5.B8Riemann

end

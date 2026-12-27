import SeedCore.V5.Green.B8RiemannShell
import SeedCore.V5.Green.B8RiemannAsymptotic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval

/-!
# Uniform O(1/N) finite-volume error on the central box

Subtracting the two Poisson equations cancels the singular point exactly.
A quadratic barrier absorbs the constant background. For either sign of
the error, the resulting function has strictly negative positive Laplacian
on the inner quarter of the box and hence reaches its maximum outside it.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

/-- All central representatives, allowing both faces in the even case. -/
def box (N : ℕ) : Set Site := {x | ∀ i, |(x i : ℝ)| ≤ (N : ℝ) / 2}

def inner (N : ℕ) (x : Site) : Prop := ∀ i, |(x i : ℝ)| < (N : ℝ) / 4

def latticeLap (u : Site → ℝ) (x : Site) : ℝ :=
  ∑ i, (2 * u x - u (x + axis i) - u (x - axis i))

def heatMass : ℝ := 2 * ∫ s in Ioi (0 : ℝ), 31 * (1 + s ^ 2)⁻¹

/-- All constants are independent of the observation point and box size. -/
def volumeConstant : ℝ := 256 * tailMass + 4 * heatMass + 1

variable {N : ℕ} {x : Site}

theorem box_finite (N : ℕ) : (box N).Finite := by
  refine (Set.finite_Icc (fun _ : Fin 3 => -(N : ℤ)) (fun _ => (N : ℤ))).subset ?_
  intro x hx
  have hb (i : Fin 3) : -(N : ℤ) ≤ x i ∧ x i ≤ (N : ℤ) := by
    have hh : |(x i : ℝ)| ≤ N := (hx i).trans (half_le_self (Nat.cast_nonneg N))
    exact_mod_cast abs_le.mp hh
  exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩

theorem inner_neighbors (hn : (4 : ℝ) ≤ N) (hx : inner N x) (i : Fin 3) :
    x + axis i ∈ box N ∧ x - axis i ∈ box N := by
  have hstep (j : Fin 3) : |(axis i j : ℝ)| ≤ 1 := by
    by_cases hj : j = i <;> simp [axis, hj]
  constructor
  · intro j
    rw [Pi.add_apply, Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith [hx j, hstep j])
  · intro j
    rw [Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [hx j, hstep j])

theorem latticeLap_max (hn : (4 : ℝ) ≤ N) (u : Site → ℝ) (hx : inner N x)
    (hmax : ∀ y ∈ box N, u y ≤ u x) : 0 ≤ latticeLap u x := by
  refine Finset.sum_nonneg fun i _ => ?_
  obtain ⟨hp, hm⟩ := inner_neighbors hn hx i
  linarith [hmax _ hp, hmax _ hm]

theorem maximum_on_shell (hn : (4 : ℝ) ≤ N) (u : Site → ℝ)
    (hneg : ∀ y ∈ box N, inner N y → latticeLap u y < 0)
    {C : ℝ} (hb : ∀ y ∈ box N, ¬ inner N y → u y ≤ C) (hx : x ∈ box N) : u x ≤ C := by
  classical
  have hm {y : Site} : y ∈ (box_finite N).toFinset ↔ y ∈ box N := (box_finite N).mem_toFinset
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (box_finite N).toFinset u ⟨x, hm.mpr hx⟩
  apply (hmax x (hm.mpr hx)).trans
  refine hb y (hm.mp hy) ?_
  intro hi
  exact (hneg y (hm.mp hy) hi).not_ge (latticeLap_max hn u hi fun z hz => hmax z (hm.mpr hz))

theorem latticeLap_add (u v : Site → ℝ) (x : Site) :
    latticeLap (fun y => u y + v y) x = latticeLap u x + latticeLap v x := by
  rw [latticeLap, latticeLap, latticeLap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem latticeLap_sub (u v : Site → ℝ) (x : Site) :
    latticeLap (fun y => u y - v y) x = latticeLap u x - latticeLap v x := by
  rw [latticeLap, latticeLap, latticeLap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem latticeLap_scale (c : ℝ) (u : Site → ℝ) (x : Site) :
    latticeLap (fun y => c * u y) x = c * latticeLap u x := by
  rw [latticeLap, latticeLap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem latticeLap_sq (x : Site) : latticeLap (fun y => radius y ^ 2) x = -6 := by
  have h (i : Fin 3) : 2 * radius x ^ 2 - radius (x + axis i) ^ 2 - radius (x - axis i) ^ 2 =
      -2 := by
    simp only [radius_sq, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.add_apply,
      Pi.sub_apply, Int.cast_add, Int.cast_sub]
    rw [Finset.sum_eq_single i]
    · simp [axis]
      ring
    · intro j _ hj
      simp [axis, hj]
      ring
    · simp
  simp only [latticeLap, h]
  norm_num

theorem latticeLap_infinite (x : Site) :
    latticeLap (fun y => (infiniteGreen y).re) x = if x = 0 then 1 else 0 := by
  have h := congrArg Complex.re (infiniteGreen_poisson x)
  simpa only [latticeLap, Complex.re_sum, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, apply_ite Complex.re, Complex.one_re, Complex.zero_re]
    using h

theorem radius_coordinate (x : Site) (i : Fin 3) : |(x i : ℝ)| ≤ radius x := by
  rw [radius, Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq_abs]
  exact Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

theorem radius_sq_box (hx : x ∈ box N) : radius x ^ 2 ≤ (N : ℝ) ^ 2 := by
  rw [radius_sq]
  calc
    _ ≤ ∑ _ : Fin 3, ((N : ℝ) / 2) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith [sq_nonneg (N : ℝ)]

theorem infiniteGreen_scaled_bound (hx : 0 < radius x) :
    radius x * ‖infiniteGreen x‖ ≤ heatMass := by
  have he : (radius x : ℂ) * infiniteGreen x = 2 * ∫ s in Ioi 0, heatProfile x s := by
    rw [infiniteGreen_scaled x hx, ← integral_const_mul]
    rfl
  have hi : ‖∫ s in Ioi 0, heatProfile x s‖ ≤ ∫ s in Ioi (0 : ℝ), 31 * (1 + s ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul 31).integrableOn ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
    exact heatProfile_bound x hx (mem_Ioi.mp hs)
  have he' := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, norm_mul, Complex.norm_ofNat] at he'
  rw [he']
  exact mul_le_mul_of_nonneg_left hi (by norm_num)


/-!
## Characterization by decay and the lattice Poisson equation
-/

theorem infiniteGreen_vanishes :
    Tendsto (fun x => (infiniteGreen x).re) (comap radius atTop) (𝓝 0) := by
  have ht : Tendsto radius (comap radius atTop) atTop := tendsto_comap
  have hh := ((Complex.continuous_re.tendsto _).comp infiniteGreen_farField).div_atTop ht
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
  simp only [Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_div_cancel_left₀ _ hx.ne']

theorem decaying_subharmonic_nonpos (u : Site → ℝ)
    (hu : Tendsto u (comap radius atTop) (𝓝 0)) (hsub : ∀ x, latticeLap u x ≤ 0) (x : Site) :
    u x ≤ 0 := by
  by_contra! h
  let ε := u x / 3
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp (hu.eventually (gt_mem_nhds hε)))
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (max (2 * radius x) (4 * R)))
  obtain ⟨hn, hn'⟩ := max_lt_iff.mp hN
  obtain ⟨hx, hr⟩ := max_lt_iff.mp hn'
  have hp : (0 : ℝ) < N := by linarith
  have hb : x ∈ box N := fun i => (radius_coordinate x i).trans (by linarith)
  let c := ε / (N : ℝ) ^ 2
  have hc : 0 < c := by unfold c; positivity
  let w (y : Site) := u y + c * radius y ^ 2
  have hm : w x ≤ ε + ε := by
    refine maximum_on_shell hn.le w ?_ ?_ hb
    · intro y _ _
      unfold w
      rw [latticeLap_add, latticeLap_scale, latticeLap_sq]
      linarith [hsub y]
    · intro y hy hi
      unfold inner at hi
      push Not at hi
      obtain ⟨i, hi⟩ := hi
      have hh : R ≤ radius y := by linarith [radius_coordinate y i]
      have hsmall : u y < ε := hR _ hh y rfl
      refine add_le_add hsmall.le ?_
      exact (mul_le_mul_of_nonneg_left (radius_sq_box hy) hc.le).trans_eq
        (div_mul_cancel₀ _ (sq_pos_of_pos hp).ne')
  have hh : u x ≤ w x := le_add_of_nonneg_right (by positivity)
  unfold ε at hm
  linarith

theorem infiniteGreen_nonneg (x : Site) : 0 ≤ (infiniteGreen x).re := by
  have hd : Tendsto (fun y => (-1) * (infiniteGreen y).re) (comap radius atTop) (𝓝 0) := by
    simpa only [mul_zero] using infiniteGreen_vanishes.const_mul (-1)
  have he := decaying_subharmonic_nonpos _ hd (fun y => by
    rw [latticeLap_scale, latticeLap_infinite]
    split <;> norm_num) x
  linarith

/-- The Fourier integral gives the unique real solution vanishing at infinity. -/
theorem infiniteGreen_unique (u : Site → ℝ)
    (hu : Tendsto u (comap radius atTop) (𝓝 0))
    (hl : ∀ x, latticeLap u x = if x = 0 then 1 else 0) :
    u = fun x => (infiniteGreen x).re := by
  funext x
  have hd := infiniteGreen_vanishes
  have ha := decaying_subharmonic_nonpos _ (show Tendsto
    (fun y => u y - (infiniteGreen y).re) (comap radius atTop) (𝓝 0) by
      simpa only [sub_zero] using hu.sub hd)
    (fun y => by rw [latticeLap_sub, hl, latticeLap_infinite, sub_self]) x
  have hb := decaying_subharmonic_nonpos _ (show Tendsto
    (fun y => (infiniteGreen y).re - u y) (comap radius atTop) (𝓝 0) by
      simpa only [sub_zero] using hd.sub hu)
    (fun y => by rw [latticeLap_sub, hl, latticeLap_infinite, sub_self]) x
  linarith

variable [NeZero N]

def defect (N : ℕ) [NeZero N] (x : Site) : ℝ :=
  (torusGreen N (wrap N x)).re - (infiniteGreen x).re

def barrier (N : ℕ) [NeZero N] (b : ℝ) (x : Site) : ℝ :=
  b * (N : ℝ) * defect N x + ((N : ℝ) ^ 2)⁻¹ * radius x ^ 2

theorem wrap_box_zero_iff (hx : x ∈ box N) : wrap N x = 0 ↔ x = 0 := by
  constructor
  · intro he
    funext i
    have hh := wrap_apply (N := N) x i
    rw [he, Pi.zero_apply, map_zero, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh
    rw [Int.natAbs_natCast, ← Nat.cast_lt (α := ℝ), Nat.cast_natAbs, Int.cast_abs]
    exact (hx i).trans_lt (half_lt_self (by exact_mod_cast NeZero.pos N))
  · rintro rfl
    exact wrap_zero N

theorem latticeLap_periodic (N : ℕ) [NeZero N] (x : Site) :
    latticeLap (fun y => (torusGreen N (wrap N y)).re) x = charge N (wrap N x) := by
  have h := congrArg Complex.re (torusGreen_poisson (wrap N x))
  simpa only [latticeLap, stencil, Complex.re_sum, Complex.sub_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re, wrap_add, wrap_sub]
    using h

theorem latticeLap_defect (hx : x ∈ box N) : latticeLap (defect N) x = -(1 / (N : ℝ) ^ 3) := by
  unfold defect
  rw [latticeLap_sub, latticeLap_periodic, latticeLap_infinite, charge]
  simp only [wrap_box_zero_iff hx]
  ring

theorem latticeLap_barrier_neg (hx : x ∈ box N) {b : ℝ} (hb : -1 ≤ b) :
    latticeLap (barrier N b) x < 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold barrier
  rw [latticeLap_add, latticeLap_scale, latticeLap_scale, latticeLap_defect hx, latticeLap_sq]
  field_simp
  linarith

theorem defect_on_shell (hx : x ∈ box N) (hi : ¬ inner N x) :
    |(N : ℝ) * defect N x| ≤ 256 * tailMass + 4 * heatMass := by
  unfold inner at hi
  push Not at hi
  obtain ⟨i, hi⟩ := hi
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hq := hi.trans (radius_coordinate x i)
  have hr : 0 < radius x := lt_of_lt_of_le (by positivity) hq
  have ht := torusGreen_shell_bound x hi (hx i)
  rw [norm_mul, Complex.norm_natCast] at ht
  rw [defect, mul_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn.le).trans ht
  · rw [abs_mul, abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn.le).trans ?_
    linarith [mul_le_mul_of_nonneg_right hq (norm_nonneg (infiniteGreen x)),
      infiniteGreen_scaled_bound hr]

theorem barrier_on_shell (hx : x ∈ box N) (hi : ¬ inner N x) {b : ℝ} (hb : |b| ≤ 1) :
    barrier N b x ≤ volumeConstant := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [barrier, volumeConstant, mul_assoc]
  refine add_le_add ?_ ?_
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (defect_on_shell hx hi)
  · rw [inv_mul_le_iff₀ (sq_pos_of_pos hn), mul_one]
    exact radius_sq_box hx

theorem defect_bound (hn : (4 : ℝ) ≤ N) (hx : x ∈ box N) :
    |(N : ℝ) * defect N x| ≤ volumeConstant := by
  have h (b : ℝ) (hb : |b| ≤ 1) : b * ((N : ℝ) * defect N x) ≤ volumeConstant := by
    have hh := maximum_on_shell hn (barrier N b)
      (fun _ hy _ => latticeLap_barrier_neg hy (abs_le.mp hb).1)
      (fun _ hy hi => barrier_on_shell hy hi hb) hx
    rw [barrier, mul_assoc] at hh
    exact (le_add_of_nonneg_right (by positivity)).trans hh
  exact abs_le.mpr ⟨by linarith [h (-1) (by norm_num)], by simpa using h 1 (by norm_num)⟩

/-- The error is O(1/N) on the entire central box, including the origin. -/
theorem fourierSum_uniform_error (hn : (4 : ℝ) ≤ N) (hx : x ∈ box N) :
    ‖fourierSum N x - infiniteGreen x‖ ≤ volumeConstant / N := by
  have hp : (0 : ℝ) < N := by linarith
  rw [← torusGreen_wrap, ← torusGreen_real, ← infiniteGreen_real, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ hp, mul_comm, ← abs_of_pos hp, ← abs_mul]
  exact defect_bound hn hx


/-- Exact value of the radial comparison integral for the maximum norm. -/
theorem tailMass_eq : tailMass = 8 := by
  let g (t : ℝ) := (t / (1 + t)) ^ 3 / 3
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt g (t ^ 2 * ((1 + t) ^ 4)⁻¹) t := by
    have hp : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one (mem_Ici.mp ht)
    have h := (((hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) hp.ne').pow 3).div_const 3
    convert! h using 1
    norm_num
    field_simp
  have hl : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  have ht : Tendsto (fun t : ℝ => t / (1 + t)) atTop (𝓝 1) := by
    have hh := (tendsto_inv_atTop_zero.comp hl).const_sub 1
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t hp
    rw [Function.comp_apply]
    field_simp
    ring
  have hg : Tendsto g atTop (𝓝 (1 / 3)) := by
    simpa only [one_pow] using (ht.pow 3).div_const 3
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun t ht => by have := mem_Ioi.mp ht; positivity) hg
  have hv : volume.real (Metric.ball (0 : Freq) 1) = 8 := by
    rw [measureReal_def, Real.volume_pi_ball _ zero_lt_one]
    norm_num
  have hm := integral_fun_norm_addHaar (volume : Measure Freq) (fun u => ((1 + u) ^ 4)⁻¹)
  change (∫ x : Freq, ((1 + ‖x‖) ^ 4)⁻¹) = 8
  rw [hm, hv, show Module.finrank ℝ Freq = 3 by simp [Freq]]
  simp only [smul_eq_mul, show 3 - 1 = (2 : ℕ) by decide, hi]
  norm_num [g]

theorem heatMass_eq : heatMass = 31 * π := by
  rw [heatMass, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero]
  ring

theorem volumeConstant_eq : volumeConstant = 2049 + 124 * π := by
  rw [volumeConstant, tailMass_eq, heatMass_eq]
  ring

/-- A numerical bound, with no attempt to minimize the constant. -/
theorem fourierSum_uniform_error_explicit (hn : (4 : ℝ) ≤ N) (hx : x ∈ box N) :
    ‖fourierSum N x - infiniteGreen x‖ ≤ (2049 + 124 * π) / N := by
  rw [← volumeConstant_eq]
  exact fourierSum_uniform_error hn hx


/-- The neutralizing background forces a variation of at least 1/(192 N)
between the center and some point on the outer part of the box. -/
theorem defect_oscillation (N : ℕ) [NeZero N] (hn : (4 : ℝ) ≤ N) :
    ∃ y ∈ box N, (N : ℝ) * defect N 0 + 1 / 192 ≤ (N : ℝ) * defect N y := by
  classical
  have hp : (0 : ℝ) < N := by linarith
  let u (z : Site) := (N : ℝ) * defect N z - (12 * (N : ℝ) ^ 2)⁻¹ * radius z ^ 2
  have h0 : (0 : Site) ∈ box N := by
    intro i
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hm {y : Site} : y ∈ (box_finite N).toFinset ↔ y ∈ box N := (box_finite N).mem_toFinset
  obtain ⟨y, hy, hmax⟩ :=
    Finset.exists_max_image (box_finite N).toFinset u ⟨0, hm.mpr h0⟩
  have he : ¬ inner N y := by
    intro hi
    have hpos := latticeLap_max hn u hi fun z hz => hmax z (hm.mpr hz)
    unfold u at hpos
    rw [latticeLap_sub, latticeLap_scale, latticeLap_scale, latticeLap_defect (hm.mp hy),
      latticeLap_sq] at hpos
    field_simp at hpos
    linarith
  unfold inner at he
  push Not at he
  obtain ⟨i, hi⟩ := he
  have hr : 1 / 192 ≤ (12 * (N : ℝ) ^ 2)⁻¹ * radius y ^ 2 := by
    have hs := pow_le_pow_left₀ (by positivity) (hi.trans (radius_coordinate y i)) 2
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  have h := hmax 0 (hm.mpr h0)
  have hz : radius 0 = 0 := by simp [radius]
  unfold u at h
  rw [hz] at h
  exact ⟨y, hm.mp hy, by linarith⟩

/-- Sharpness of the uniform order. At least one representative in every
box of side N ≥ 4 has error at least 1/(384 N). -/
theorem fourierSum_uniform_error_lower (N : ℕ) [NeZero N] (hn : (4 : ℝ) ≤ N) :
    ∃ x ∈ box N, 1 / (384 * (N : ℝ)) ≤ ‖fourierSum N x - infiniteGreen x‖ := by
  have hp : (0 : ℝ) < N := by linarith
  obtain ⟨y, hy, hgap⟩ := defect_oscillation N hn
  have h0 : (0 : Site) ∈ box N := by
    intro i
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hnorm (z : Site) : ‖fourierSum N z - infiniteGreen z‖ = |defect N z| := by
    rw [← torusGreen_wrap, ← torusGreen_real, ← infiniteGreen_real, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    rfl
  by_cases hb : 1 / (384 * (N : ℝ)) ≤ |defect N 0|
  · exact ⟨0, h0, hb.trans_eq (hnorm 0).symm⟩
  refine ⟨y, hy, ?_⟩
  rw [hnorm]
  have hl := (abs_lt.mp (lt_of_not_ge hb)).1
  rw [← neg_div, div_lt_iff₀ (by positivity)] at hl
  exact (div_le_iff₀ (by positivity)).mpr (by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (defect N y)) hp.le])

end SeedCore.V5.B8Riemann

end

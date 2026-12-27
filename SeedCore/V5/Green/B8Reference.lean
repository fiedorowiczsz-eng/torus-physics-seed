import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import SeedCore.L6_LocalConsistency
import SeedCore.L6_VariantB

/-!
Semidiscrete reference results from external Wave 33B checks,
CenteredB and Dispersion. Rechecked here from source, with separate
names. No assumption on the phase of a fully discrete trajectory is
imported. The conversion of one-sided numerical observations is new.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Ref.CenteredB
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (before)
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_VariantB.Fourier.VariantB
open Filter Topology

theorem trig_limit :
    Tendsto (fun x : ℝ => (Real.sin x - x * Real.cos x) / x ^ 3) (𝓝[≠] 0) (𝓝 (1/3)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun x => x * Real.sin x) (g' := fun x => 3 * x ^ 2)
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ ?_
  · refine ((Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv ?_
    ring
  · simpa using! (hasDerivAt_id' x).pow 3
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (show x ≠ 0 from hx))
  · simpa using! (Real.continuous_sin.sub
      (continuous_id'.mul Real.continuous_cos)).continuousWithinAt
        (x := 0) (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  · simpa using! (continuous_id'.pow 3 : Continuous (fun x : ℝ => x ^ 3)).continuousWithinAt
        (x := 0) (s := ({0}ᶜ : Set ℝ)) |>.tendsto
  · apply (Real.tendsto_sin_div_nhdsNE_zero.div_const 3).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have ha : x ≠ 0 := hx
    field_simp

def bias (N : ℕ) : ℝ := (factor 0 - factor (δ N) * Real.cos (δ N)) / meshH N ^ 2

theorem bias_identity (N : ℕ) (hN : 2 ≤ N) :
    bias N = Real.pi * ((Real.sin (δ N) - δ N * Real.cos (δ N)) / δ N ^ 3) /
      (Real.sin (δ N) / δ N) := by
  have ha := Real.pi_pos
  have hd := δpos N
  have hh := hpos N
  have hs := Real.sin_pos_of_pos_of_lt_pi hd (δsmall hN)
  rw [bias, factor, factor, Real.sinc_zero, Real.sinc_of_ne_zero hd.ne']
  field_simp
  rw [δ]
  ring

theorem bias_limit : Tendsto bias atTop (𝓝 (Real.pi / 3)) := by
  have hd : Tendsto δ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall
      fun n => show δ n ≠ 0 from (δpos n).ne')
    change Tendsto (fun n => 2 * Real.pi * meshH n) _ _
    simpa using hlim.const_mul (2 * Real.pi)
  have he := ((trig_limit.comp hd).const_mul Real.pi).div
    (Real.tendsto_sin_div_nhdsNE_zero.comp hd) (by norm_num)
  rw [div_one, ← mul_div_assoc, mul_one] at he
  exact he.congr' ((eventually_ge_atTop 2).mono fun n hn => (bias_identity n hn).symm)

def point (N : ℕ) : X N :=
  SeedCore.L6_LocalConsistency.Local.lowerSite N (fun _ => 1/8)

def signal (N : ℕ) := bias N * Real.sin (4 * Real.pi * physCoord N (point N) 0)

theorem signal_limit : Tendsto signal atTop (𝓝 (Real.pi / 3)) := by
  have hc := tendsto_pi_nhds.mp
    (SeedCore.L6_LocalConsistency.Local.lowerSite_tendsto (fun _ => 1/8)) 0
  have he := bias_limit.mul (Real.continuous_sin.continuousAt.tendsto.comp (hc.const_mul (4 * Real.pi)))
  have hf : Int.fract (1/8 : ℝ) = 1/8 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hf, show 4 * Real.pi * (1/8) = Real.pi/2 by ring, Real.sin_pi_div_two, mul_one] at he
  exact he

def observed (m r t : ℝ) (N : ℕ) (x : X N) :=
  (centeredRead N (path m r N (t/meshH N)) x).2.1 0 -
    (full.limit m t (physCoord N x)).2.1 0

theorem centered_error (m r t : ℝ) (N : ℕ) (hN : 2 ≤ N) (x : X N) :
    observed m r t N x = t * meshH N ^ 2 * bias N *
      Real.sin (4 * Real.pi * physCoord N x 0) := by
  have hc := avgE_error N hN 0 x
  rw [show weights 0 = 1 from rfl, one_mul] at hc
  change ((readState N (path m r N (t/meshH N)) x).2.1 0 +
      (readState N (path m r N (t/meshH N)) (before 0 x)).2.1 0) / 2 -
      (full.limit m t (physCoord N x)).2.1 0 = _
  have hid : t * meshH N ^ 2 * bias N = t * (factor 0 - factor (δ N) * Real.cos (δ N)) := by
    have hh := hpos N
    unfold bias
    field_simp
  rw [first_axis_cont, first_axis_grid m r t N hN, first_axis_grid m r t N hN, hid]
  norm_num [contInitA]
  unfold avgE at hc
  linear_combination -t * hc

theorem point_error (m r t : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    observed m r t N (point N) = t * meshH N ^ 2 * signal N := by
  rw [centered_error m r t N hN, signal, mul_assoc (t * meshH N ^ 2)]

theorem critical_error (m r a : ℝ) :
    Tendsto (fun N => observed m r (a / meshH N ^ 2) N (point N))
      atTop (𝓝 (a * (Real.pi / 3))) := by
  apply (signal_limit.const_mul a).congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [point_error _ _ _ _ hN, div_mul_cancel₀ _ (pow_ne_zero 2 (hpos N).ne')]

theorem centered_necessary (m r : ℝ) (T : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N)
    (hw : Window T centeredRead (path m r) (full.limit m)) :
    Tendsto (fun N => T N * meshH N ^ 2) atTop (𝓝 0) := by
  have hz : Tendsto (fun N => observed m r (T N) N (point N)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨j,hj⟩ := hw ε he
    refine (eventually_ge_atTop j).mono fun N hN => ?_
    have hx := hj N hN (T N) (abs_of_nonneg (hT N)).le (point N)
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff] at hx
    have h := (dist_pi_lt_iff he).mp (max_lt_iff.mp hx.2).1 0
    rw [Real.dist_eq, sub_zero, observed]
    rwa [Real.dist_eq] at h
  have he := hz.div signal_limit (by positivity)
  rw [zero_div] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 2, signal_limit.eventually_ne (by positivity)] with N hN h
  change observed m r (T N) N (point N) / signal N = _
  rw [point_error _ _ _ _ hN, mul_div_cancel_right₀ _ h]

theorem centered_iff (m : ℝ) (T : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N) :
    Window T centeredRead (path m 0) (full.limit m) ↔
      Tendsto (fun N => T N * meshH N ^ 2) atTop (𝓝 0) :=
  ⟨centered_necessary m 0 T hT, path_growing_zero m T⟩

/-- Najlepszy asymptotyczny współczynnik jednolity dla składowej podłużnej.
Wartość graniczna nie wystarcza na ciągu siatek zawierających punkt 1/8. -/
def UniformBound (m r C : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ t : ℝ, ∀ x : X N, |observed m r t N x| ≤ |t| * meshH N ^ 2 * C

theorem any_larger (m r C : ℝ) (hc : Real.pi / 3 < C) : UniformBound m r C := by
  have hh : Tendsto (fun n => |bias n|) atTop (𝓝 (Real.pi / 3)) := by
    simpa only [abs_of_pos (show (0 : ℝ) < Real.pi / 3 by positivity)] using bias_limit.abs
  unfold UniformBound
  filter_upwards [eventually_ge_atTop 2, hh.eventually (gt_mem_nhds hc)] with N hN h
  intro t x
  rw [centered_error m r t N hN, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (meshH N))]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    (mul_le_mul_of_nonneg_left h.le (by positivity))

theorem none_smaller (m r C : ℝ) (h : UniformBound m r C) : Real.pi / 3 ≤ C := by
  refine le_of_tendsto signal_limit ?_
  unfold UniformBound at h
  filter_upwards [eventually_ge_atTop 2, h] with N hN hb
  have hz := (le_abs_self _).trans (hb 1 (point N))
  rw [point_error _ _ _ _ hN, abs_one, one_mul] at hz
  exact le_of_mul_le_mul_left hz (sq_pos_of_pos (hpos _))

theorem best_uniform (m r : ℝ) :
    IsGLB {C | UniformBound m r C} (Real.pi / 3) := by
  constructor
  · intro C hC
    exact none_smaller m r C hC
  · intro b hb
    by_contra! h
    obtain ⟨c,hc,hc'⟩ := exists_between h
    exact hc'.not_ge (hb (show UniformBound m r c from any_larger m r c hc))

theorem sin_sub_pos {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi) :
    0 < Real.sin x - x * Real.cos x := by
  let f (z : ℝ) := Real.sin z - z * Real.cos z
  have hm : StrictMonoOn f (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id'.mul Real.continuous_cos)).continuousOn
    intro z hz
    rw [interior_Icc, Set.mem_Ioo] at hz
    have hd : HasDerivAt f (z * Real.sin z) z := by
      exact ((Real.hasDerivAt_sin z).sub
        ((hasDerivAt_id' z).mul (Real.hasDerivAt_cos z))).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos hz.1 (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  simpa [f] using hm (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hx.le,hx'.le⟩ hx

theorem sin_sub_strict {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi) :
    x ^ 2 * Real.sin x < 3 * (Real.sin x - x * Real.cos x) := by
  let f (z : ℝ) := 3 * (Real.sin z - z * Real.cos z) - z^2 * Real.sin z
  have hm : StrictMonoOn f (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ ?_
    · exact (continuous_const.mul (Real.continuous_sin.sub
        (continuous_id'.mul Real.continuous_cos))).sub
          ((continuous_id'.pow 2).mul Real.continuous_sin) |>.continuousOn
    intro z hz
    rw [interior_Icc, Set.mem_Ioo] at hz
    have hd : HasDerivAt f (z * (Real.sin z - z * Real.cos z)) z := by
      refine ((((Real.hasDerivAt_sin z).sub
        ((hasDerivAt_id' z).mul (Real.hasDerivAt_cos z))).const_mul 3).sub
        (((hasDerivAt_id' z).pow 2).mul (Real.hasDerivAt_sin z))).congr_deriv ?_
      norm_num
      ring
    rw [hd.deriv]
    exact mul_pos hz.1 (sin_sub_pos hz.1 hz.2)
  have he := hm (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hx.le,hx'.le⟩ hx
  simpa [f, sub_pos] using he

theorem bias_gt (N : ℕ) (hN : 2 ≤ N) : Real.pi / 3 < bias N := by
  rw [bias_identity N hN]
  have hp := Real.pi_pos
  have hd := δpos N
  have hs := Real.sin_pos_of_pos_of_lt_pi hd (δsmall hN)
  have he := sin_sub_strict hd (δsmall hN)
  field_simp
  nlinarith [mul_lt_mul_of_pos_left he hp]

def eighth (j : ℕ) : X (8*j+7) := fun _ => ⟨j+1, by change j+1 < 8*j+7+1; omega⟩

theorem eighth_exact (j : ℕ) :
    Real.sin (4 * Real.pi * physCoord (8*j+7) (eighth j) 0) = 1 := by
  have he : 4 * Real.pi * physCoord (8*j+7) (eighth j) 0 = Real.pi / 2 := by
    change 4 * Real.pi * (((j+1 : ℕ) : ℝ) * meshH (8*j+7)) = Real.pi / 2
    unfold meshH
    push_cast
    field_simp
    ring
  rw [he, Real.sin_pi_div_two]

theorem uniform_iff (m r C : ℝ) : UniformBound m r C ↔ Real.pi / 3 < C := by
  refine ⟨fun h => ?_, any_larger m r C⟩
  obtain ⟨j,hj⟩ := eventually_atTop.mp (show ∀ᶠ N in atTop, ∀ t : ℝ, ∀ x : X N,
    |observed m r t N x| ≤ |t| * meshH N ^ 2 * C from h)
  have hN : 2 ≤ 8*j+7 := by omega
  have hz := (le_abs_self _).trans (hj (8*j+7) (by omega) 1 (eighth j))
  rw [centered_error _ _ _ _ hN, eighth_exact, mul_one, abs_one, one_mul] at hz
  exact lt_of_lt_of_le (bias_gt _ hN) (le_of_mul_le_mul_left hz (sq_pos_of_pos (hpos _)))

end SeedCore.V5.B8Ref.CenteredB
end
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Ref.Dispersion
open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_VariantB.Fourier.VariantB
open Filter Topology

def p : ℝ := 2 * Real.pi
def pN (n : ℕ) := Real.sin (meshH n * p) / meshH n
def shift (n : ℕ) := (1 - Real.cos (meshH n * p)) / meshH n ^ 2
def en (m : ℝ) := Real.sqrt (p ^ 2 + m ^ 2)
def enN (m r : ℝ) (n : ℕ) :=
  Real.sqrt (pN n ^ 2 + (m + r * meshH n * shift n) ^ 2)

theorem pp : 0 < p := by unfold p; positivity
theorem ep (m : ℝ) : 0 < en m := by
  have := pp
  unfold en
  positivity

theorem shift_limit : Tendsto shift atTop (𝓝 (p ^ 2 / 2)) := by
  have hh : Tendsto (fun n => meshH n * p / 2) atTop (𝓝 0) := by
    simpa using (hlim.mul_const p).div_const 2
  have hs : Tendsto (fun n => Real.sinc (meshH n * p / 2)) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero, Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp hh
  have hb := (hs.pow 2).const_mul (p ^ 2 / 2)
  rw [one_pow, mul_one] at hb
  refine hb.congr (fun n => ?_)
  have hp := pp
  have hn := hpos n
  have ht := Real.cos_two_mul_eq_one_sub (meshH n * p / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
  simp only [shift, ht, Real.sinc_of_ne_zero (show meshH n * p / 2 ≠ 0 by positivity)]
  field_simp
  ring

theorem scaled_sine (T : ℕ → ℝ)
    (ht : Tendsto (fun n => T n * meshH n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => T n * (pN n - p)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => |T n * meshH n ^ 2| * (p ^ 3 / 6)) atTop (𝓝 0) := by
    simpa using ht.abs.mul_const (p ^ 3 / 6)
  refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) h
  have x : |pN n - p| ≤ (p ^ 3 / 6) * meshH n ^ 2 := by
    simpa only [pN, p, sid, angle, freq, axis, ite_true, Int.cast_one, mul_one,
      abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] using
      d_sid_bound n (axis 0 1) 0
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (meshH n)), mul_assoc,
    mul_comm (meshH n ^ 2)]
  exact mul_le_mul_of_nonneg_left x (abs_nonneg _)

theorem p_limit : Tendsto pN atTop (𝓝 p) := by
  have h := scaled_sine (fun _ => 1) (by simpa using hlim_sq)
  simpa using h.add_const p

theorem en_limit (m r : ℝ) : Tendsto (enN m r) atTop (𝓝 (en m)) := by
  have h := ((hlim.const_mul r).mul shift_limit).const_add m
  rw [mul_zero, zero_mul, add_zero] at h
  exact ((p_limit.pow 2).add (h.pow 2)).sqrt

theorem eventual_en (m r : ℝ) : ∀ᶠ n in atTop, 0 < enN m r n :=
  (en_limit m r).eventually (lt_mem_nhds (ep m))

/-- Granica przyrostu fazy dla dowolnej skali czasu z zanikiem T h². -/
theorem phase_limit (m r : ℝ) (T : ℕ → ℝ) (b : ℝ)
    (h₂ : Tendsto (fun n => T n * meshH n ^ 2) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => T n * meshH n * (m * r)) atTop (𝓝 b)) :
    Tendsto (fun n => T n * (enN m r n - en m)) atTop (𝓝 (b * p ^ 2 / (2 * en m))) := by
  have he := ep m
  have hi := (scaled_sine T h₂).mul (p_limit.add_const p)
  have hj := (h₁.mul shift_limit).const_mul 2
  have hk := h₂.mul ((shift_limit.const_mul r).pow 2)
  have hd := (en_limit m r).add_const (en m)
  have H := ((hi.add hj).add hk).div hd (by positivity)
  rw [show (0 : ℝ) * (p+p) + 2 * (b * (p ^ 2 / 2)) + 0 * (r * (p ^ 2 / 2)) ^ 2 =
        b * p ^ 2 by ring, ← two_mul] at H
  refine H.congr (fun n => ?_)
  have hn : 0 ≤ enN m r n := Real.sqrt_nonneg _
  have ea : enN m r n ^ 2 = pN n ^ 2 + (m + r * meshH n * shift n) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have eb : en m ^ 2 = p ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  rw [Pi.div_apply, div_eq_iff (show enN m r n + en m ≠ 0 by positivity)]
  linear_combination -T n * ea + T n * eb

theorem ode_formula (m : ℝ) (z : Y) (u : DiracSpinor) (t w : ℝ)
    (hw : 0 < w) (hs : (∑ a, z a ^ 2) + m ^ 2 = w ^ 2) :
    flow (dGen m z) t u =
      Real.cos (w*t) • u + Real.sin (w*t) • (w⁻¹ • dGen m z u) := by
  let G := dGen m z
  let f : ℝ → DiracSpinor := fun s => Real.cos (w*s) • u + Real.sin (w*s) • (w⁻¹ • G u)
  have hG : G (G u) = (-(w ^ 2)) • u := by
    rw [show G = dGen m z from rfl, d_gen_sq, hs, ← Complex.ofReal_neg, Complex.coe_smul]
  have fd (s : ℝ) : HasDerivAt f (G (f s)) s := by
    have d := (hasDerivAt_id' s).const_mul w
    refine ((d.cos.smul_const u).add (d.sin.smul_const (w⁻¹ • G u))).congr_deriv ?_
    dsimp only [f, id_eq]
    have sm (c : ℝ) (x : DiracSpinor) : G (c • x) = c • G x := (G.restrictScalars ℝ).map_smul c x
    rw [map_add, sm, sm, sm, hG, add_comm]
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  have h := ODE_solution_unique_univ (s := fun _ => Set.univ)
    (v := fun _ => G) (f := fun s => flow G s u) (g := f) (t₀ := 0)
    (fun _ => G.lipschitzWith.lipschitzOnWith)
    (fun s => ⟨flow_deriv G s u, trivial⟩) (fun s => ⟨fd s, trivial⟩)
    (by simp [f])
  exact congrFun h t

theorem supported (i : Fin 6) :
    ∃ a : Fin 3, ∃ b : ℤ, kd i = axis a b ∧ (b = 1 ∨ b = -1) := by
  fin_cases i
  · exact ⟨0, 1, rfl, .inl rfl⟩
  · exact ⟨0, -1, rfl, .inr rfl⟩
  · exact ⟨1, 1, rfl, .inl rfl⟩
  · exact ⟨1, -1, rfl, .inr rfl⟩
  · exact ⟨2, 1, rfl, .inl rfl⟩
  · exact ⟨2, -1, rfl, .inr rfl⟩

theorem six_modes (m r : ℝ) (N : ℕ) (i : Fin 6) :
    (∑ a, freq (kd i) a ^ 2) = p ^ 2 ∧
    (∑ a, sid N (kd i) a ^ 2) = pN N ^ 2 ∧
    massN m r N (kd i) = m + r * meshH N * shift N := by
  obtain ⟨a,b,h,hb⟩ := supported i
  rw [h]
  refine ⟨?_,?_,?_⟩
  · rw [Finset.sum_eq_single a]
    · rcases hb with rfl | rfl <;> simp [freq, axis, p]
    · intro c _ hca; simp [freq, axis, hca]
    · simp
  · rw [Finset.sum_eq_single a]
    · rcases hb with rfl | rfl <;> simp [sid, angle, freq, axis, pN, p, neg_div]
    · intro c _ hca; simp [sid, angle, freq, axis, hca]
    · simp
  · rw [massN, Finset.sum_eq_single a]
    · have hN := hpos N
      rcases hb with rfl | rfl <;> simp [shift, angle, freq, axis, p] <;> field_simp
    · intro c _ hca; simp [angle, freq, axis, hca]
    · simp

def coeff (m : ℝ) (i : Fin 6) :=
  (en m)⁻¹ • (dGen m (freq (kd i)) (spin i))
def coeffN (m r : ℝ) (n : ℕ) (i : Fin 6) :=
  (enN m r n)⁻¹ • (dGen (massN m r n (kd i)) (sid n (kd i)) (spin i))

theorem continuum (m t : ℝ) (i : Fin 6) :
    full.psiAmp m t i =
      Real.cos (en m*t) • spin i + Real.sin (en m*t) • coeff m i := by
  apply ode_formula m (freq (kd i)) (spin i) t (en m) (ep m)
  rw [(six_modes m 0 0 i).1, en, Real.sq_sqrt (by positivity)]

theorem discrete (m r t : ℝ) (n : ℕ) (i : Fin 6) (h : 0 < enN m r n) :
    full.psiN m r n t i =
      Real.cos (enN m r n*t) • spin i + Real.sin (enN m r n*t) • coeffN m r n i := by
  apply ode_formula (massN m r n (kd i)) (sid n (kd i)) (spin i) t (enN m r n) h
  obtain ⟨_,hs,hm⟩ := six_modes m r n i
  rw [hm, hs, enN, Real.sq_sqrt (by positivity)]

theorem coeff_limit (m r : ℝ) (i : Fin 6) :
    Tendsto (fun n => coeffN m r n i) atTop (𝓝 (coeff m i)) := by
  have hc : Tendsto (fun n => dGen (massN m r n (kd i)) (sid n (kd i)) (spin i)) atTop
      (𝓝 (dGen m (freq (kd i)) (spin i))) := by
    have hu : Tendsto (fun n => dErr r (kd i) * meshH n * ‖spin i‖) atTop (𝓝 0) := by
      simpa using (hlim.const_mul (dErr r (kd i))).mul_const ‖spin i‖
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hu)
    intro n
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (d_bound m r n (kd i)) (norm_nonneg _))
  unfold coeffN coeff
  exact ((en_limit m r).inv₀ (ep m).ne').smul hc

def major (m r : ℝ) (T : ℕ → ℝ) (n : ℕ) (i : Fin 6) : ℝ :=
  |T n * (enN m r n - en m)| * (‖spin i‖ + ‖coeff m i‖) + ‖coeffN m r n i - coeff m i‖

theorem major_zero (m r : ℝ) (T : ℕ → ℝ)
    (ht : Tendsto (fun n => T n * (enN m r n - en m)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i, major m r T n i) atTop (𝓝 0) := by
  have hi (i : Fin 6) : Tendsto (fun n => major m r T n i) atTop (𝓝 0) := by
    have hc := tendsto_iff_norm_sub_tendsto_zero.mp (coeff_limit m r i)
    simpa only [major, abs_zero, zero_mul, add_zero] using
      (ht.abs.mul_const (‖spin i‖ + ‖coeff m i‖)).add hc
  simpa using tendsto_finsetSum Finset.univ (fun i _ => hi i)

theorem major_bounds (m r : ℝ) (T : ℕ → ℝ) (n : ℕ) (i : Fin 6)
    (h : 0 < enN m r n) {t : ℝ} (ht : |t| ≤ T n) :
    ‖full.psiN m r n t i - full.psiAmp m t i‖ ≤ major m r T n i := by
  have hb : |enN m r n * t - en m * t| ≤ |T n * (enN m r n - en m)| := by
    rw [← sub_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ T n from (abs_nonneg t).trans ht),
      mul_comm _ |t|]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  rw [discrete m r t n i h, continuum, add_sub_add_comm, major, mul_add, add_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((Real.abs_cos_sub_cos_le _ _).trans hb) (norm_nonneg _)
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (Real.sin (enN m r n * t) • coeff m i) _).trans ?_
    rw [add_comm _ ‖coeffN m r n i - coeff m i‖, ← smul_sub, ← sub_smul, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))
      (mul_le_mul_of_nonneg_right ((Real.abs_sin_sub_sin_le _ _).trans hb) (norm_nonneg _))

/-- Dwa warunki wystarczają bez żadnej hipotezy o znaku lub zerowaniu m i r. -/
theorem sufficient (m r : ℝ) (T : ℕ → ℝ)
    (h₂ : Tendsto (fun n => T n * meshH n ^ 2) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => T n * meshH n * (m * r)) atTop (𝓝 0)) :
    Window T centeredRead (path m r) (full.limit m) := by
  intro ε he
  have hphase := phase_limit m r T 0 h₂ h₁
  rw [zero_mul, zero_div] at hphase
  have ht := (major_zero m r T hphase).eventually (gt_mem_nhds he)
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.and (eventual_en m r))
  obtain ⟨l,hl⟩ := full.growing_maxwell m r emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun n hn => em_bound n hn) T h₂ ε he
  refine ⟨max 2 (max j l), fun n hn t h x => ?_⟩
  obtain ⟨hn₂,hjl⟩ := max_le_iff.mp hn
  obtain ⟨hnj,hnl⟩ := max_le_iff.mp hjl
  rw [path, ite_eq_left hn₂, Prod.dist_eq, max_lt_iff]
  refine ⟨?_,(hl n hnl t h x).2⟩
  rw [Data.lattice, read_average]
  have hi := spin_nonexpanding full.kd (full.psiN m r n t) (full.psiAmp m t) (physCoord n x)
    (major m r T n) 1 (fun i => by rw [mul_one]; exact major_bounds m r T n i (hj n hnj).2 h)
  rw [mul_one] at hi
  exact hi.trans_lt (hj n hnj).1

theorem even_sum (w t : ℝ) (u : ℝ → Fin 6 → DiracSpinor) (v : Fin 6 → DiracSpinor)
    (hu : ∀ s i, u s i = Real.cos (w*s) • spin i + Real.sin (w*s) • v i) (y : Y) :
    sumSpin kd (u t) y + sumSpin kd (u (-t)) y =
      (2 * Real.cos (w*t)) • contInitPsi y := by
  rw [sumSpin, sumSpin, ← Finset.sum_add_distrib, ← spin_init, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [atSpin, atSpin, atSpin, ← smul_add, smul_comm (2 * Real.cos (w * t)), hu, hu,
    mul_neg, Real.cos_neg, Real.sin_neg, neg_smul, add_add_add_comm, add_neg_cancel, add_zero,
    two_mul, add_smul]

theorem cosine_test (m r : ℝ) (T : ℕ → ℝ)
    (hw : Window T centeredRead (path m r) (full.limit m)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ T n →
      |Real.cos (enN m r n*t) - Real.cos (en m*t)| < ε := by
  obtain ⟨j,hj⟩ := hw ε he
  filter_upwards [eventually_ge_atTop j, eventually_ge_atTop 2, eventual_en m r] with n hn hn₂ hw'
  intro t ht
  have B (s : ℝ) (hs : |s| ≤ T n) :
      dist (sumSpin kd (full.psiN m r n s) (physCoord n 0))
        (sumSpin kd (full.psiAmp m s) (physCoord n 0)) < ε := by
    have h := hj n hn s hs 0
    rw [path, ite_eq_left hn₂, Data.lattice, read_average, Prod.dist_eq, max_lt_iff] at h
    exact h.1
  have hb := (dist_add_add_le _ _ _ _).trans_lt
    (add_lt_add (B t ht) (B (-t) (by rwa [abs_neg])))
  rw [even_sum (enN m r n) t _ (coeffN m r n) (fun s i => discrete m r s n i hw'),
      even_sum (en m) t _ (coeff m) (continuum m), dist_eq_norm, ← sub_smul,
      norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  have hv : ‖contInitPsi (physCoord n 0)‖ = 1 := by
    simp [contInitPsi, physCoord, Prod.norm_def, uniformDims]
  rw [hv, mul_one] at hb
  linarith

def period (m : ℝ) := p / en m
def jumps (m b : ℝ) (n : ℕ) := ⌊b / (period m * meshH n)⌋₊
def times (m b : ℝ) (n : ℕ) : ℝ := jumps m b n * period m

theorem period_pos (m : ℝ) : 0 < period m := div_pos pp (ep m)
theorem time_pos (m b : ℝ) (n : ℕ) : 0 ≤ times m b n :=
  mul_nonneg (Nat.cast_nonneg _) (period_pos _).le

theorem time_le (m b : ℝ) (hb : 0 < b) (n : ℕ) : times m b n * meshH n ≤ b := by
  have hh := mul_pos (period_pos m) (hpos n)
  rw [times, mul_assoc]
  exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hb.le hh.le))

theorem time_limit (m b : ℝ) (hb : 0 < b) :
    Tendsto (fun n => times m b n * meshH n) atTop (𝓝 b) := by
  have ht : Tendsto (fun n => b - period m * meshH n) atTop (𝓝 b) := by
    simpa using (hlim.const_mul (period m)).const_sub b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ (time_le m b hb)
  intro n
  have hd := mul_pos (period_pos m) (hpos n)
  have he := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (b / (period m * meshH n)))
  change b - period m * meshH n ≤ times m b n * meshH n
  rw [times, jumps, mul_assoc]
  rw [add_mul, one_mul] at he
  linarith

theorem time_period (m b : ℝ) (n : ℕ) :
    en m * times m b n = (jumps m b n : ℝ) * (2 * Real.pi) := by
  rw [times, mul_left_comm, period, mul_div_cancel₀ _ (ep m).ne']
  rfl

theorem drift (m r : ℝ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun n => |Real.cos (enN m r n * times m b n) - Real.cos (en m * times m b n)|)
      atTop (𝓝 |Real.cos (b * (m*r) * p ^ 2 / (2 * en m)) - 1|) := by
  have ht := time_limit m b hb
  have h₂ : Tendsto (fun n => times m b n * meshH n ^ 2) atTop (𝓝 0) := by
    simp_rw [sq, ← mul_assoc]
    simpa using ht.mul hlim
  have hp := phase_limit m r (times m b) (b * (m*r)) h₂ (ht.mul_const (m*r))
  refine (((Real.continuous_cos.tendsto _).comp hp).sub_const 1).abs.congr (fun n => ?_)
  dsimp only [Function.comp_apply]
  have ha : enN m r n * times m b n =
      times m b n * (enN m r n - en m) + (jumps m b n : ℝ) * (2 * Real.pi) := by
    rw [← time_period]
    ring
  rw [ha, time_period, Real.cos_add_nat_mul_two_pi, Real.cos_nat_mul_two_pi]

theorem massive_necessary (m r : ℝ) (hm : m*r ≠ 0) (T : ℕ → ℝ)
    (ht : ∀ n, 0 ≤ T n) (hw : Window T centeredRead (path m r) (full.limit m)) :
    Tendsto (fun n => T n * meshH n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let k := (m*r) * p ^ 2 / (2 * en m)
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero hm (pow_ne_zero _ pp.ne'))
    (mul_ne_zero two_ne_zero (ep m).ne')
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min he (div_pos pp (abs_pos.mpr hk)))
  have hb₁ := (lt_min_iff.mp hb').1
  have hb₂ := (lt_div_iff₀ (abs_pos.mpr hk)).mp (lt_min_iff.mp hb').2
  have hsmall : |b * k| < 2 * Real.pi := by rwa [abs_mul, abs_of_pos hb]
  have ha : 0 < |Real.cos (b * (m*r) * p ^ 2 / (2 * en m)) - 1| := by
    rw [mul_assoc b, mul_div_assoc]
    apply abs_pos.mpr
    rw [sub_ne_zero]
    exact (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hsmall).1 (abs_lt.mp hsmall).2).not.mpr
      (mul_ne_zero hb.ne' hk)
  have hd := (drift m r b hb).eventually (lt_mem_nhds (half_lt_self ha))
  filter_upwards [hd, cosine_test m r T hw _ (half_pos ha)] with n hn hbnd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (ht n) (hpos n).le)]
  by_contra! hlarge
  have hh : |times m b n| ≤ T n := by
    rw [abs_of_nonneg (time_pos _ _ _)]
    exact le_of_mul_le_mul_right ((time_le m b hb n).trans (hb₁.le.trans hlarge)) (hpos n)
  exact (not_lt_of_ge hn.le) (hbnd _ hh)

/-- Pełna klasyfikacja. W szczególności przy zerowej masie wystarczy T h² → 0
nawet z niezerowym parametrem Wilsona. -/
theorem sharp_centered (m r : ℝ) (T : ℕ → ℝ) (ht : ∀ n, 0 ≤ T n) :
    Window T centeredRead (path m r) (full.limit m) ↔
      Tendsto (fun n => T n * meshH n ^ 2) atTop (𝓝 0) ∧
        (m * r ≠ 0 → Tendsto (fun n => T n * meshH n) atTop (𝓝 0)) := by
  refine ⟨fun h => ⟨SeedCore.V5.B8Ref.CenteredB.centered_necessary m r T ht h,fun hm =>
    massive_necessary m r hm T ht h⟩,fun h => sufficient m r T h.1 ?_⟩
  by_cases hm : m*r = 0
  · simp [hm]
  · simpa only [zero_mul] using (h.2 hm).mul_const (m*r)

theorem massless_iff (r : ℝ) (T : ℕ → ℝ) (ht : ∀ n, 0 ≤ T n) :
    Window T centeredRead (path 0 r) (full.limit 0) ↔
      Tendsto (fun n => T n * meshH n ^ 2) atTop (𝓝 0) := by
  simp [sharp_centered 0 r T ht]

theorem massive_iff (m r : ℝ) (hm : m*r ≠ 0) (T : ℕ → ℝ) (ht : ∀ n, 0 ≤ T n) :
    Window T centeredRead (path m r) (full.limit m) ↔
      Tendsto (fun n => T n * meshH n) atTop (𝓝 0) := by
  rw [sharp_centered m r T ht]
  refine ⟨fun h => h.2 hm,fun h => ⟨?_,fun _ => h⟩⟩
  simp_rw [sq, ← mul_assoc]
  simpa using h.mul hlim

end SeedCore.V5.B8Ref.Dispersion
end

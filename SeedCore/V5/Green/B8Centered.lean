import SeedCore.V5.Green.B8Longitudinal
import SeedCore.V5.Green.B8Reference

/-!
Sharp windows for the actual centered integrator. Only one time direction
per mesh is observed, which can vary arbitrarily with N. At the end we
recover both phase quadratures from two observations in that direction.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B8Time

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Filter Topology
open SeedCore.L6_VariantB.Fourier.VariantB

open SeedCore.V5.B8Ref.CenteredB

def measured (m r : ℝ) (t : ℕ → ℝ) (N k : ℕ) (x : X N) :=
  (centeredRead N (fullSteps m r t N k) x).2.1 0 -
    (full.limit m (k*t N) (physCoord N x)).2.1 0

theorem exact_centered (m r : ℝ) (t : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (k : ℕ) (x : X N) :
    measured m r t N k x = observed m r (k*t N) N x := by
  unfold measured observed
  change ((readState N (fullSteps m r t N k) x).2.1 0 +
      (readState N (fullSteps m r t N k) (before 0 x)).2.1 0) / 2 - _ =
    ((readState N (path m r N (k*t N/meshH N)) x).2.1 0 +
      (readState N (path m r N (k*t N/meshH N)) (before 0 x)).2.1 0) / 2 - _
  rw [first_axis_discrete _ _ _ _ hN,first_axis_discrete _ _ _ _ hN]

theorem exact_bias (m r : ℝ) (t : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (k : ℕ) (x : X N) :
    measured m r t N k x = (k*t N) * meshH N ^ 2 * bias N *
      Real.sin (4 * Real.pi * physCoord N x 0) := by
  rw [exact_centered _ _ _ _ hN,centered_error _ _ _ _ hN]

theorem exact_bound_iff (m r C : ℝ) (t : ℕ → ℝ) (ht : ∀ N, 0 < |t N|) :
    (∀ᶠ N in atTop, ∀ k : ℕ, ∀ x : X N,
      |measured m r t N k x| ≤ (k:ℝ) * |t N| * meshH N ^ 2 * C) ↔ Real.pi / 3 < C := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := eventually_atTop.mp (show ∀ᶠ N in atTop, ∀ k : ℕ, ∀ x : X N,
      |measured m r t N k x| ≤ (k:ℝ) * |t N| * meshH N ^ 2 * C from h)
    have hN : 2 ≤ 8*j+7 := by omega
    have hz := hj (8*j+7) (by omega) 1 (eighth j)
    rw [exact_bias _ _ _ _ hN, eighth_exact, mul_one, Nat.cast_one, one_mul, one_mul,
      abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (meshH (8*j+7))),abs_of_pos (lt_trans (by positivity)
        (bias_gt _ hN))] at hz
    exact (bias_gt _ hN).trans_le (le_of_mul_le_mul_left hz
      (mul_pos (ht _) (sq_pos_of_pos (hpos _))))
  · intro h
    have hx := (uniform_iff m r C).mpr h
    unfold UniformBound at hx
    filter_upwards [eventually_ge_atTop 2,hx] with N hN hv k x
    rw [exact_centered _ _ _ _ hN]
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] using hv (k*t N) x

theorem first_necessary (m r : ℝ) (T t : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N)
    (ht : ∀ N, 0 < |t N|) (hf : Tendsto (fun N => |t N| * meshH N ^ 2) atTop (𝓝 0))
    (hw : TickWindow T t centeredRead (fullSteps m r t) (full.limit m)) :
    Tendsto (fun N => T N*meshH N^2) atTop (𝓝 0) := by
  let k := fun N => ticks (T N) |t N|
  have hz : Tendsto (fun N => measured m r t N (k N) (point N)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hw ε he] with N hx
    have hv := hx (k N) (tick_floor T t hT ht N).1 (point N)
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff] at hv
    have h := (dist_pi_lt_iff he).mp (max_lt_iff.mp hv.2).1 0
    rw [Real.dist_eq,sub_zero,measured]
    rwa [Real.dist_eq] at h
  have he := (hz.div signal_limit (by positivity)).abs
  rw [zero_div,abs_zero] at he
  refine restore_full_window T t _ hT ht (fun _ => sq_nonneg _) hf (he.congr' ?_)
  filter_upwards [eventually_ge_atTop 2,signal_limit.eventually_ne (by positivity)] with N hN h
  change |measured m r t N (k N) (point N) / signal N| = _
  rw [exact_centered _ _ _ _ hN,point_error _ _ _ _ hN,mul_div_cancel_right₀ _ h,
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (meshH N)),
    abs_of_nonneg (Nat.cast_nonneg (k N) : (0:ℝ) ≤ k N)]

theorem second_small (T t : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N) (K : ℝ)
    (hc : ∀ᶠ N in atTop, t N ^ 2 ≤ K * meshH N^2)
    (h₂ : Tendsto (fun N => T N*meshH N^2) atTop (𝓝 0)) :
    Tendsto (fun N => T N*t N^2) atTop (𝓝 0) := by
  have hk := h₂.const_mul K
  rw [mul_zero] at hk
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
    (Eventually.of_forall fun N => mul_nonneg (hT N) (sq_nonneg _))
  filter_upwards [hc] with N h
  exact (mul_le_mul_of_nonneg_left h (hT N)).trans_eq (by ring)

theorem centered_suffices (m r : ℝ) (T t : ℕ → ℝ) (ht : ∀ᶠ N in atTop, |t N| ≤ 1)
    (h₂ : Tendsto (fun N => T N*meshH N^2) atTop (𝓝 0))
    (h₁ : m*r ≠ 0 → Tendsto (fun N => T N*meshH N) atTop (𝓝 0))
    (hc : Tendsto (fun N => T N*t N^2) atTop (𝓝 0)) :
    TickWindow T t centeredRead (fullSteps m r t) (full.limit m) := by
  have hs := (SeedCore.V5.B8Ref.Dispersion.sufficient m r T h₂ (by
    by_cases h : m*r = 0
    · simp [h]
    · simpa only [zero_mul] using (h₁ h).mul_const (m*r)))
  intro ε he
  obtain ⟨j,hj⟩ := hs (ε/2) (half_pos he)
  have hc' := growing_clock full m r emN (fun _ => C)
    ((eventually_ge_atTop 7).mono fun N h => em_bound N h) T t ht hc true (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop j,hc'] with N hN h' h n hn x
  have hv := hj N h' (n*t N) (clock hn) x
  rw [path,ite_eq_left hN] at hv
  rw [full_eq m r t N hN]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (h n hn x) hv).trans_eq (add_halves ε))

end SeedCore.V5.B8Time

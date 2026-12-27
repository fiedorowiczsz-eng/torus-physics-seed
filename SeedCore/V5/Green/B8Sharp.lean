import SeedCore.V5.Green.B8Centered
import SeedCore.V5.Green.B8Periods
import SeedCore.V5.Green.B8Transverse

/-!
Sharp resolution and time-step conditions for the full initial data B.
The only hypothesis on the steps is nonvanishing and convergence to zero.
Thus T d² is sharp, independently of the two sharp spatial exponents.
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

open SeedCore.V5.B8Ref.Dispersion hiding discrete

theorem spin_necessary (m r : ℝ) (hm : m*r ≠ 0) (T t : ℕ → ℝ)
    (hT : ∀ n, 0 ≤ T n) (ht : ∀ N, 0 < |t N|)
    (hz : Tendsto (fun N => |t N|) atTop (𝓝 0))
    (hf : Tendsto (fun N => T N*t N^2) atTop (𝓝 0))
    (hw : TickWindow T t centeredRead (fullSteps m r t) (full.limit m)) :
    Tendsto (fun n => T n * meshH n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let k := (m*r) * p ^ 2 / (2 * en m)
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero hm (pow_ne_zero _ pp.ne'))
    (mul_ne_zero two_ne_zero (ep m).ne')
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (half_pos he) (div_pos pp (abs_pos.mpr hk)))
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
  filter_upwards [hd,phase_test m r T t ht hz hf hw b _ (half_pos ha)] with n hn hbnd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hT n) (hpos n).le)]
  by_contra! hlarge
  have hh : 2*times m b n ≤ T n := by
    apply le_of_mul_le_mul_right _ (hpos n)
    linarith [time_le m b hb n]
  exact (not_lt_of_ge hn.le) (hbnd hh)

theorem raw_iff (m r : ℝ) (T t : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (ht : ∀ N, 0 < |t N|) (hz : Tendsto (fun N => |t N|) atTop (𝓝 0)) :
    TickWindow T t readState (fullSteps m r t) (full.limit m) ↔
      Tendsto (fun N => T N*meshH N) atTop (𝓝 0) ∧
      Tendsto (fun N => T N*t N^2) atTop (𝓝 0) := by
  constructor
  · intro hw
    have hs := raw_necessary m r T t hT ht (by simpa using hz.mul hlim) hw
    exact ⟨hs, Oscillator.temporal_necessary m r T t false hT ht hz
      (Oscillator.focused_raw m r T t hs) hw⟩
  · rintro ⟨hs,hf⟩ ε he
    have hb := growing_raw full m r emN (fun _ => C)
      ((eventually_ge_atTop 7).mono fun N hx => em_bound N hx) T t
      (hz.eventually (ge_mem_nhds zero_lt_one)) hf hs ε he
    filter_upwards [eventually_ge_atTop 2,hb] with N hN h n hn x
    rw [full_eq m r t N hN]
    exact h n hn x

theorem centered_iff (m r : ℝ) (T t : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (ht : ∀ N, 0 < |t N|) (hz : Tendsto (fun N => |t N|) atTop (𝓝 0)) :
    TickWindow T t centeredRead (fullSteps m r t) (full.limit m) ↔
      Tendsto (fun N => T N*meshH N^2) atTop (𝓝 0) ∧
      (m*r ≠ 0 → Tendsto (fun N => T N*meshH N) atTop (𝓝 0)) ∧
      Tendsto (fun N => T N*t N^2) atTop (𝓝 0) := by
  constructor
  · intro hw
    have hs := first_necessary m r T t hT ht (by simpa using hz.mul hlim_sq) hw
    have hf := Oscillator.temporal_necessary m r T t true hT ht hz
      (Oscillator.focused_centered m r T t hs) hw
    exact ⟨hs,fun h => spin_necessary m r h T t hT ht hz hf hw,hf⟩
  · exact fun h => centered_suffices m r T t (hz.eventually (ge_mem_nhds zero_lt_one))
      h.1 h.2.1 h.2.2

theorem centered_linear_steps (m r : ℝ) (T t : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (ht : ∀ N, 0 < |t N|) {K : ℝ} (hb : ∀ᶠ N in atTop, |t N| ≤ K * meshH N) :
    TickWindow T t centeredRead (fullSteps m r t) (full.limit m) ↔
      Tendsto (fun N => T N*meshH N^2) atTop (𝓝 0) ∧
      (m*r ≠ 0 → Tendsto (fun N => T N*meshH N) atTop (𝓝 0)) := by
  have hz : Tendsto (fun N => |t N|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlim.const_mul K) (Eventually.of_forall fun _ => abs_nonneg _) hb
  rw [centered_iff m r T t hT ht hz]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,second_small T t hT (K^2) ?_ h.1⟩⟩
  filter_upwards [hb] with N hn
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hn _

theorem iff_semidiscrete (m r : ℝ) (T t : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (ht : ∀ N, 0 < |t N|) (hz : Tendsto (fun N => |t N|) atTop (𝓝 0)) (center : Bool) :
    TickWindow T t (Read center) (fullSteps m r t) (full.limit m) ↔
      Window T (Read center) (path m r) (full.limit m) ∧
      Tendsto (fun N => T N*t N^2) atTop (𝓝 0) := by
  cases center
  · rw [show Read false = readState from rfl,raw_iff m r T t hT ht hz,path_window_iff _ _ _ hT]
  · rw [show Read true = centeredRead from rfl,centered_iff m r T t hT ht hz,
      sharp_centered _ _ _ hT,and_assoc]

end SeedCore.V5.B8Time

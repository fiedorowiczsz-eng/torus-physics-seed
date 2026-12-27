import SeedCore.V5.Green.B8Transport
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

/-!
Longitudinal dynamics in physical time. No CFL or bound on the number of
steps is used in this part. The identity also holds for negative steps.
-/
theorem curl_axis (p : Y) (hp : ∀ a, a ≠ 0 → p a = 0) (v : Pol) :
    curlSq p v 0 = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b = 0
  · rw [hb, sub_self, mul_zero]
  · rw [hp _ hb, Complex.ofReal_zero, zero_mul]

theorem axial_affine (p : Y) (hp : ∀ a, a ≠ 0 → p a = 0) (v : EM) (d : ℝ) (k : ℕ) :
    ((mStep p d)^[k] v).1 0 = v.1 0 - (k*d) • v.2 0 ∧
    ((mStep p d)^[k] v).2 0 = v.2 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    simp only [mStep, mE, Pi.add_apply, Pi.smul_apply, curl_axis _ hp, smul_zero, add_zero,
      mHalf, Pi.sub_apply, ih.1, ih.2, and_true]
    module

theorem affine_kernel (p : Y) (v : EM) (ha : curlSq p v.1 = 0) (he : curlSq p v.2 = 0)
    (d : ℝ) (k : ℕ) :
    (mStep p d)^[k] v = (v.1 - ((k:ℝ)*d) • v.2,v.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ]
    simp only [mStep,mE,mHalf,curl_sq_sub,ha,he,smul_zero,sub_zero,add_zero,Prod.mk.injEq,and_true]
    module

theorem first_amplitude (p : Y) (c d : ℝ) (k : ℕ) (i : Fin 4)
    (hp : ∀ a, km i a = 0 → p a = 0) :
    ((mStep p d)^[k] (amps c i)).1 0 = (flow (mGen p) (k*d) (amps c i)).1 0 := by
  rw [affine_a _ _ _ hp]
  cases i using Fin.cases with
  | zero =>
    exact (axial_affine _ (fun a h => hp a (by simp [km,axis,h])) _ _ _).1
  | succ b =>
    have hv (a : Fin 3) (ha : a ≠ b) : p a = 0 := hp a (by simp [km,axis,ha])
    have ha : curlSq p (amps c b.succ).1 = 0 := by simp [← rotor_square,amps]
    have he : curlSq p (amps c b.succ).2 = 0 := by
      rw [← rotor_square, supported_on_axis p (amps c b.succ).2 b hv (fun a h => by simp [amps,Ne.symm h]),
        map_zero,neg_zero]
    rw [affine_kernel p _ ha he]
    rfl

theorem first_axis_discrete (m r : ℝ) (t : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (k : ℕ)
    (x : X N) :
    (readState N (fullSteps m r t N k) x).2.1 0 =
      (readState N (path m r N (k*t N / meshH N)) x).2.1 0 := by
  rw [full_eq m r t N hN,intertwining,read_pack,path,ite_eq_left hN,Data.lattice,read_grid]
  change sumLink km (fun i => (fieldStep full N (emN N) (t N) k i).1) 0 _ =
    sumLink km (fun i => (full.fieldN N (emN N) (k*t N) i).1) 0 _
  unfold sumLink
  apply Finset.sum_congr rfl
  intro i _
  have hid := first_amplitude (sim N (km i)) (δ N) (t N) k i
    (fun a h => by simp [sim,angle,freq,h])
  exact congrArg (fun z : ℂ => (z * phase (km i) (mid N 0 (physCoord N x))).re) hid

theorem secular_discrete (m r : ℝ) (t : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (k : ℕ) :
    (readState N (fullSteps m r t N k) 0).2.1 0 -
      (full.limit m (k*t N) (physCoord N 0)).2.1 0 = -(k*t N) * (meshH N/2) := by
  rw [first_axis_discrete _ _ _ _ hN, secular_error _ _ _ _ hN]

theorem raw_lower (m r : ℝ) (t : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (k : ℕ) :
    (k:ℝ) * |t N| * (meshH N/2) ≤ dist (readState N (fullSteps m r t N k) 0)
      (full.limit m (k*t N) (physCoord N 0)) := by
  have ha := dist_le_pi_dist (readState N (fullSteps m r t N k) 0).2.1
    (full.limit m (k*t N) (physCoord N 0)).2.1 0
  rw [Real.dist_eq,secular_discrete _ _ _ _ hN,abs_mul,abs_neg,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg k),abs_of_pos (half_pos (hpos N))] at ha
  rw [Prod.dist_eq,Prod.dist_eq]
  exact ha.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem tick_floor (T t : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N) (ht : ∀ N, 0 < |t N|) (N : ℕ) :
    let k := ticks (T N) |t N|
    (k:ℝ)*|t N| ≤ T N ∧ T N < (k+1:ℝ)*|t N| := by
  dsimp only [ticks]
  rw [abs_of_nonneg (hT N)]
  exact ⟨(le_div_iff₀ (ht N)).mp (Nat.floor_le (div_nonneg (hT N) (ht N).le)),
    (div_lt_iff₀ (ht N)).mp (Nat.lt_floor_add_one _)⟩

theorem restore_full_window (T t b : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N) (ht : ∀ N, 0 < |t N|)
    (hb : ∀ N, 0 ≤ b N)
    (hf : Tendsto (fun N => |t N| * b N) atTop (𝓝 0))
    (hk : Tendsto (fun N => (ticks (T N) |t N|:ℝ)*|t N| * b N) atTop (𝓝 0)) :
    Tendsto (fun N => T N*b N) atTop (𝓝 0) := by
  have hs := hk.add hf
  rw [add_zero] at hs
  refine squeeze_zero (fun N => mul_nonneg (hT N) (hb N)) ?_ hs
  intro N
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (tick_floor T t hT ht N).2.le (hb N)).trans_eq (by ring)

theorem raw_necessary (m r : ℝ) (T t : ℕ → ℝ) (hT : ∀ N, 0 ≤ T N) (ht : ∀ N, 0 < |t N|)
    (hf : Tendsto (fun N => |t N| * meshH N) atTop (𝓝 0))
    (hw : TickWindow T t readState (fullSteps m r t) (full.limit m)) :
    Tendsto (fun N => T N*meshH N) atTop (𝓝 0) := by
  apply restore_full_window T t meshH hT ht (fun n => (hpos n).le) hf
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_ge_atTop 2,hw (ε/2) (half_pos he)] with N hN h
  have hz := (raw_lower m r t N hN _).trans_lt (h _ (tick_floor T t hT ht N).1 0)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ht N).le) (hpos N).le)]
  linarith

end SeedCore.V5.B8Time

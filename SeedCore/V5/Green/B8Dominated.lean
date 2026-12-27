import SeedCore.V5.Green.B8Projected
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

/-!
Unbounded spectra. The error majorant does not depend on n or on the
particular allowed step size. The square sum is finite for precisely
the natural input estimate on the spinor, A, E and curl A.
-/
variable {N n : ℕ} {t c T : ℝ} {w : Data3}

def window (c T : ℝ) := (1+T)*factor c

theorem window_nonneg (c : ℝ) (ht : 0 ≤ T) : 0 ≤ window c T := by
  unfold window factor
  positivity

theorem approx_bound (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (w : Data3) (k : K) :
    ‖approx m r N w t n k‖ ≤ window c T * raw w k := by
  rw [approx,window,raw,mul_assoc]
  split
  · exact grid_bound h hn _ _ _ _
  rw [norm_zero]
  have := (abs_nonneg _).trans (clock hn)
  unfold factor
  positivity

theorem target_bound (hc : 3*c^2 < 1) (ht : |t| ≤ T) (m : ℝ) (w : Data3) (k : K) :
    ‖exactSeq m w t k‖ ≤ window c T * raw w k := by
  rw [window,raw,mul_assoc]
  exact exact_bound hc ht _ _ _

def cflLoss (r c : ℝ) (N : ℕ) := spatial r N + (c * meshH N)^2

theorem cfl_loss_bound (r : ℝ) (h : CFL c N t) : loss r N t ≤ cflLoss r c N :=
  add_le_add_right ((sq_abs t).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h.2.2 2)) _

theorem loss_tends (r c : ℝ) : Tendsto (cflLoss r c) atTop (𝓝 0) := by
  unfold cflLoss spatial
  simpa only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero] using ((hlim.pow 2).add (hlim.const_mul |r|)).add ((hlim.const_mul c).pow 2)

theorem weight3_nonneg (w : Data3) (k : K) : 0 ≤ weight3 w k := by
  unfold weight3 raw
  positivity

def envelope (w : Data3) (m r c T : ℝ) (N : ℕ) (k : K) :=
  min (2*window c T * raw w k) (constant m r c T * cflLoss r c N * weight3 w k)

theorem env_pos (w : Data3) (m r c : ℝ) (ht : 0 ≤ T) (N : ℕ) (k : K) :
    0 ≤ envelope w m r c T N k := by
  have hw := window_nonneg c ht
  have hs := constant_nonneg m r c ht
  have hsp := spatial_nonneg r N
  unfold envelope cflLoss raw weight3
  exact le_min (by positivity) (mul_nonneg (by positivity) (weight3_nonneg _ _))

theorem env_control (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (w : Data3) (m r : ℝ) (k : K) :
    ‖approx m r N w t n k - exactSeq m w (n*t) k‖ ≤ envelope w m r c T N k := by
  have ht := (abs_nonneg _).trans (clock hn)
  apply le_min
  · exact ((norm_sub_le _ _).trans (add_le_add (approx_bound h hn _ _ _ _)
      (target_bound h.2.1 (clock hn) _ _ _))).trans_eq (by ring)
  exact (projected_order h hn _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cfl_loss_bound _ h)
      (constant_nonneg _ _ _ ht)) (weight3_nonneg _ _))

theorem env_zero (w : Data3) (m r c : ℝ) (ht : 0 ≤ T) (k : K) :
    Tendsto (fun N => envelope w m r c T N k) atTop (𝓝 0) := by
  have hh : Tendsto (fun N => constant m r c T * cflLoss r c N * weight3 w k) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((loss_tends r c).const_mul (constant m r c T)).mul_const (weight3 w k)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun N => env_pos _ _ _ _ ht N k) (fun _ => min_le_right _ _)

def FinitePower (p : ℕ) (w : Data3) := Summable (fun k => raw w k ^ p)
def FiniteEnergy (w : Data3) := FinitePower 2 w

theorem env_sum {p : ℕ} (hw : FinitePower p w) (hp : 0 < p) (m r c : ℝ) (ht : 0 ≤ T) :
    Tendsto (fun N => ∑' k, envelope w m r c T N k ^ p) atTop (𝓝 0) := by
  unfold FinitePower at hw
  have hlim (k : K) := (env_zero w m r c ht k).pow p
  have hs := hw.mul_left ((2*window c T)^p)
  have he (N : ℕ) (k : K) : ‖envelope w m r c T N k ^ p‖ ≤
      (2*window c T)^p * raw w k^p := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (env_pos _ _ _ _ ht _ _) p),← mul_pow]
    exact pow_le_pow_left₀ (env_pos _ _ _ _ ht _ _) (min_le_left _ _) p
  have H := tendsto_tsum_of_dominated_convergence
    (f := fun N k => envelope w m r c T N k ^ p) (g := fun _ => 0) hs
    (fun k => by simpa only [zero_pow hp.ne'] using hlim k) (Eventually.of_forall he)
  simpa only [tsum_zero] using H

end SeedCore.V5.B8Energy

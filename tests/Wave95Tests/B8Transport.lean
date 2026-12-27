import SeedCore.V5.Green.B8Transport

/-! Long-time convergence and constraint checks on physical data. -/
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

namespace Checks
open Filter Topology
open SeedCore.L6_VariantB.Fourier.VariantB

theorem finite_time (m r W : ℝ) (hw : 0 ≤ W) :
    TickWindow (fun _ => W) (fun N => meshH N / 2) readState
      (fullSteps m r (fun N => meshH N / 2)) (full.limit m) := by
  refine (sharp_window _ _ _ _ (fun _ => hw)
    (fun N => abs_pos.mpr (half_pos (hpos N)).ne')
    (fun N => (abs_of_pos (half_pos (hpos N))).trans_le (half_le_self (hpos N).le))).mpr ?_
  simpa only [mul_zero] using hlim.const_mul W

theorem growing_safe (m r : ℝ) :
    TickWindow (fun N => (Real.sqrt (meshH N))⁻¹) (fun N => - (meshH N / 2)) readState
      (fullSteps m r (fun N => - (meshH N / 2))) (full.limit m) := by
  refine (sharp_window _ _ _ _ (fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (fun N => by rw [abs_neg]; exact abs_pos.mpr (half_pos (hpos N)).ne')
    (fun N => by rw [abs_neg,abs_of_pos (half_pos (hpos N))]; exact half_le_self (hpos N).le)).mpr ?_
  have hh (N : ℕ) : (Real.sqrt (meshH N))⁻¹ * meshH N = Real.sqrt (meshH N) := by
    conv => lhs; rhs; rw [← Real.sq_sqrt (hpos N).le]
    rw [sq,inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hpos N)).ne']
  simpa only [hh,Real.sqrt_zero] using hlim.sqrt

theorem growing_fails (m r : ℝ) :
    ¬TickWindow (fun N => (meshH N)⁻¹) (fun N => meshH N / 2) readState
      (fullSteps m r (fun N => meshH N / 2)) (full.limit m) := by
  rw [sharp_window _ _ _ _ (fun N => inv_nonneg.mpr (hpos N).le)
    (fun N => abs_pos.mpr (half_pos (hpos N)).ne')
    (fun N => (abs_of_pos (half_pos (hpos N))).trans_le (half_le_self (hpos N).le))]
  intro h
  have hw : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [inv_mul_cancel₀ (hpos _).ne'] using h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hw)

theorem constraint_failure (N n : ℕ) (hN : 2 ≤ N) (bg : X N → ℝ) :
    let a := fullSteps 0 0 (fun j => meshH j / 2) N n
    gaussDW 0 bg a.1 a.2.2 ≠ 0 :=
  fun h => (not_lt.mpr hN) ((full_gauss_iff _ _ _ _ _ _).mp h)

theorem small_lattice (n : ℕ) (bg : X 1 → ℝ) :
    let a := fullSteps 1 1 (fun _ => -1) 1 n
    gaussDW 0 bg a.1 a.2.2 = 0 :=
  (full_gauss_iff _ _ _ _ _ _).mpr (by decide)

end Checks
end SeedCore.V5.B8Time

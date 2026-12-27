import SeedCore.V5.Green.B8Sharp

/-!
Independent separation of three effects. With T = 1/h and d = h/2,
the raw A₀ drift persists while the centered spin term survives precisely
when m r ≠ 0. Changing just d to √h then exposes the temporal obstruction.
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

namespace SharpTests

def long (N : ℕ) := (meshH N)⁻¹
def shortStep (N : ℕ) := meshH N / 2
def coarse (N : ℕ) := Real.sqrt (meshH N)

theorem long_pos (N : ℕ) : 0 ≤ long N := inv_nonneg.mpr (hpos N).le
theorem short_pos (N : ℕ) : 0 < |shortStep N| := abs_pos.mpr (half_pos (hpos N)).ne'
theorem coarse_pos (N : ℕ) : 0 < |coarse N| := abs_pos.mpr (Real.sqrt_pos.mpr (hpos N)).ne'
theorem coarse_small : Tendsto (fun N => |coarse N|) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero,abs_zero,coarse] using hlim.sqrt.abs

theorem bad : ¬Tendsto (fun N => long N * meshH N) atTop (𝓝 0) := by
  intro h
  have hw : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [long,inv_mul_cancel₀ (hpos _).ne'] using h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hw)

theorem good : Tendsto (fun N => long N * meshH N^2) atTop (𝓝 0) := by
  simpa only [long,sq,inv_mul_cancel_left₀ (hpos _).ne'] using
    (show Tendsto meshH atTop (𝓝 0) from hlim)

theorem spatial_split (m r : ℝ) :
    TickWindow long shortStep centeredRead (fullSteps m r shortStep) (full.limit m) ↔
      m = 0 ∨ r = 0 := by
  rw [centered_linear_steps m r _ _ long_pos short_pos (K := 1)
    (.of_forall fun N => by
      rw [one_mul,shortStep,abs_of_pos (half_pos (hpos N))]
      exact half_le_self (hpos N).le)]
  simp [good,bad,mul_eq_zero]
  tauto

theorem time_only (m r : ℝ) (h : m = 0 ∨ r = 0) :
    Window long centeredRead (path m r) (full.limit m) ∧
    ¬TickWindow long coarse centeredRead (fullSteps m r coarse) (full.limit m) := by
  have he := (iff_semidiscrete m r long coarse long_pos coarse_pos coarse_small true)
  rw [show Read true = centeredRead by rfl] at he
  have hs := (spatial_split m r).mpr h
  have hb : Tendsto (fun N => |shortStep N|) atTop (𝓝 0) := by
    simpa [shortStep] using (hlim.div_const 2).abs
  refine ⟨((iff_semidiscrete m r long shortStep long_pos short_pos hb true).mp hs).1,
    fun hc => bad ?_⟩
  simpa only [coarse,Real.sq_sqrt (hpos _).le] using (he.mp hc).2

theorem superlinear_ratio : Tendsto (fun N => coarse N / meshH N) atTop atTop := by
  have h : Tendsto coarse atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by unfold coarse; simpa only [Real.sqrt_zero] using hlim.sqrt,
      .of_forall fun N => Real.sqrt_pos.mpr (hpos N)⟩
  have hx (N : ℕ) : coarse N / meshH N = (coarse N)⁻¹ := by
    have hh : coarse N ^ 2 = meshH N := Real.sq_sqrt (hpos N).le
    rw [← hh,sq,div_mul_eq_div_div,div_self (show coarse N ≠ 0 from (Real.sqrt_pos.mpr (hpos N)).ne'),one_div]
  simp_rw [hx]
  exact h.inv_tendsto_nhdsGT_zero

theorem correct_without_CFL (m r : ℝ) (T : ℝ) (hT : 0 ≤ T) :
    TickWindow (fun _ => T) coarse readState (fullSteps m r coarse) (full.limit m) := by
  rw [raw_iff m r _ _ (fun _ => hT) coarse_pos coarse_small]
  have h : Tendsto (fun N => T * meshH N) atTop (𝓝 0) := by
    simpa using hlim.const_mul T
  simpa only [coarse,Real.sq_sqrt (hpos _).le] using And.intro h h

end SharpTests
end SeedCore.V5.B8Time

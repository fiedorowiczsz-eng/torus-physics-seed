import SeedCore.V5.Green.B8CornerLimit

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

namespace EdgeCFL
open scoped Real

/-- The ratio approaches the limiting Courant number strictly from below. -/
def borderline (N : ℕ) := ((1-meshH N/2)/Real.sqrt 3) * meshH N

theorem borderline_limit :
    Tendsto (fun N => borderline N / meshH N) atTop (𝓝 (1 / Real.sqrt 3)) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (hlim.div_const 2)).div_const (Real.sqrt 3)
  rw [zero_div,sub_zero] at hh
  exact hh.congr fun N => by rw [borderline,mul_div_cancel_right₀ _ (hpos N).ne']

theorem borderline_tends : Tendsto borderline atTop (𝓝 0) := by
  have ht := borderline_limit.mul hlim
  rw [mul_zero] at ht
  exact ht.congr (fun N => div_mul_cancel₀ _ (hpos N).ne')

theorem borderline_inside (N : ℕ) : 0 < borderline N ∧
    3 * (borderline N / meshH N)^2 < 1 := by
  have hh : meshH N ≤ 1 := by
    rw [meshH,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hp := hpos N
  have hu : 0 < 1-meshH N/2 := by linarith
  rw [borderline,mul_div_cancel_right₀ _ hp.ne',div_pow,Real.sq_sqrt (by norm_num)]
  exact ⟨by positivity,by nlinarith⟩

theorem borderline_no_margin : ¬ Margin borderline := by
  rintro ⟨c,hc⟩
  have hs : 1 / Real.sqrt 3 ≤ c :=
    le_of_tendsto borderline_limit (hc.mono fun N h =>
      (div_le_iff₀ (hpos N)).mpr ((le_abs_self _).trans h.2.2))
  obtain ⟨N,hN⟩ := hc.exists
  have hu := (sq_le_sq₀ (by positivity) hN.1.le).mpr hs
  rw [div_pow,Real.sq_sqrt (by norm_num)] at hu
  linarith [hN.2.1]

end EdgeCFL
end SeedCore.V5.B8Energy

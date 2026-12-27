import SeedCore.V5.EYMH.B4EYProbe
import SeedCore.L5_BPSIntegralAndRNAsymptotics

/-! # Kontrola normalizacji na analitycznym monopolu Prasada–Sommerfielda -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set Filter Coord SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_BPSIntegralAndRNAsymptotics
open scoped Topology

def flatBPS : Fields := profiles (fun _ => 0) (fun _ => 0) bpsW bpsH

theorem flatBPS_regular {a b : ℝ} (ha : 0 < a) : Regular a b flatBPS := by
  have hw : ContinuousOn bpsW (Icc a b) := fun _ hr =>
    (bps_first_order_eqs (ha.trans_le hr.1)).1.continuousAt.continuousWithinAt
  have hh : ContinuousOn bpsH (Icc a b) := fun _ hr =>
    (bps_first_order_eqs (ha.trans_le hr.1)).2.continuousAt.continuousWithinAt
  intro i
  cases i with
  | mass => exact C1.const a b 0
  | logA => exact C1.const a b 0
  | yangMills =>
    have hd : ContinuousOn (fun r => -(bpsW r * bpsH r)) (Icc a b) := (hw.mul hh).neg
    exact C1.of_derivative hd (fun _ hr => (bps_first_order_eqs (ha.trans_le hr.1)).1)
  | higgs =>
    have hd : ContinuousOn (fun r => (1 - (bpsW r) ^ 2) / r ^ 2) (Icc a b) :=
      (continuousOn_const.sub (hw.pow 2)).div (continuousOn_pow 2)
        (fun _ hr => pow_ne_zero 2 (radial_ne ha hr))
    exact C1.of_derivative hd (fun _ hr => (bps_first_order_eqs (ha.trans_le hr.1)).2)

/-- Oba równania strumieniowe wynikają z pierwszego rzędu BPS. -/
theorem flatBPS_matter {r : ℝ} (hr : 0 < r) : MatterAt 0 flatBPS r := by
  obtain ⟨hw, hh⟩ := bps_first_order_eqs hr
  have ew : fluxW flatBPS =ᶠ[𝓝 r] (fun x => -(bpsW x * bpsH x)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    simp [fluxW, radialA, radialN, metricN, flatBPS, profiles, (bps_first_order_eqs hx).1.deriv]
  have eh : fluxH flatBPS =ᶠ[𝓝 r] (fun x => 1 - (bpsW x) ^ 2) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hx' : 0 < x := hx
    simp [fluxH, radialA, radialN, metricN, flatBPS, profiles, (bps_first_order_eqs hx').2.deriv,
      mul_div_cancel₀ _ (pow_ne_zero 2 hx'.ne')]
  constructor
  · refine (((hw.mul hh).neg).congr_of_eventuallyEq ew).congr_deriv ?_
    simp only [radialA, flatBPS, profiles, Real.exp_zero]
    ring
  · refine (((hw.fun_pow 2).const_sub 1).congr_of_eventuallyEq eh).congr_deriv ?_
    simp only [radialA, flatBPS, profiles, Real.exp_zero]
    ring

theorem flatBPS_bfm {r : ℝ} (hr : 0 < r) : BFMAt 0 0 flatBPS r := by
  refine ⟨⟨?_, ?_⟩, flatBPS_matter hr⟩
  · simpa [flatBPS, profiles, bfmMassDeriv] using hasDerivAt_const r (0 : ℝ)
  · simpa [flatBPS, profiles, bfmLogADeriv] using hasDerivAt_const r (0 : ℝ)

theorem flatBPS_stationary {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Stationary 0 0 a b flatBPS ∧ ProbeStationary 0 a b flatBPS :=
  (decoupled_iff_bfm 0 ha hab (flatBPS_regular ha)).mpr
    (fun _ hr => flatBPS_bfm (ha.trans hr.1))

/-- Tym samym funkcjonałem materii obliczamy dokładnie energię przedziałową v4. -/
theorem flatBPS_energy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    matterAction 0 a b flatBPS = bpsBoundary b - bpsBoundary a := by
  rw [← bps_interval_energy_exact ha hab]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro r hr
  obtain ⟨hw, hh⟩ := bps_first_order_eqs (ha.trans_le hr.1)
  simp only [flatBPS, profiles, Real.exp_zero, energy, jet, hw.deriv, hh.deriv, metricN,
    kinetic, potential, flatRadialEnergy]
  ring

theorem flatBPS_total_energy :
    Tendsto (fun R : ℝ => matterAction 0 (1 / R) R flatBPS) atTop (𝓝 1) := by
  have h : Tendsto (fun R : ℝ => bpsBoundary R - bpsBoundary (1 / R)) atTop (𝓝 1) := by
    simpa only [sub_zero] using bpsBoundary_tendsto_one_atTop.sub bpsBoundary_tendsto_zero_atZero
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hpos := zero_lt_one.trans_le hR
  exact (flatBPS_energy (one_div_pos.mpr hpos)
    ((one_div_le_one_div_of_le zero_lt_one hR).trans (by simpa using hR))).symm

end SeedCore.V5.B4EY

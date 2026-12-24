import SeedCore.Bridges.Matter_SelfClock_Bridge
import SeedCore.Bridges.Matter_ChangingGeometry_Bridge

/-!
One concrete coupling rule. Each of the two ports left by the splitter carries
its own reversible clock. We use its actual angle, plus a common offset, as
the mixing angle of the corresponding half-cycle. This last identification is
a model choice. No mass or frequency splitting is supplied to the construction.

The signed contrast can be read from the initial spinor alone. Two independent
measurements converge to the same mass for a visible, regular branch.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.Bridges.Matter_ClockInertia_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
open SeedCore.Bridges.Matter_InvariantMass_Bridge SeedCore.Bridges.Matter_SelfClock_Bridge
open SeedCore.Bridges.Matter_GeometricGap_Bridge
open Filter Topology

def portA (κ : ℝ) (u : SeedPair) := gaugePairMix κ 0 u 0
def portB (κ : ℝ) (u : SeedPair) := gaugePairMix κ (-0) 0 u
def tick (α : ℝ) (w : SeedPair) (h : ℝ) := α + h * blochX w / 2
def contrast (κ : ℝ) (u : SeedPair) := Real.cos (2*κ) * blochX u / 2
def visibility (κ : ℝ) (u : SeedPair) := |Real.sin (2*κ)| * ‖u.1^2-u.2^2‖

theorem tick_clock (α : ℝ) (w : SeedPair) (h : ℝ) :
    Q (tick α w h) w = Q α (H h w) := by
  rw [H,Q_add,tick]

theorem tick_constant_data (α : ℝ) (w : SeedPair) (t h : ℝ) :
    tick α (H t w) h = tick α w h := by simp [tick,H_axis]

theorem contrast_ports (κ : ℝ) (u : SeedPair) :
    blochX (portA κ u)/2 - blochX (portB κ u)/2 = contrast κ u := by
  rw [portA,portB,left_read,right_read,contrast,Real.cos_two_mul']
  ring

theorem tick_difference (κ α h : ℝ) (u : SeedPair) :
    tick α (portA κ u) h - tick α (portB κ u) h = h * contrast κ u := by
  rw [← contrast_ports]
  unfold tick
  ring

theorem tick_slope (α : ℝ) (u : SeedPair) :
    HasDerivAt (tick α u) (blochX u/2) 0 := by
  unfold tick
  simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (blochX u)).div_const 2).const_add α

def measuredEnergy (A v α κ : ℝ) (u : SeedPair) (h : ℝ) :=
  Matter_WalkGenerator_Bridge.energyStep A v h (tick α (portA κ u) h) (tick α (portB κ u) h)

def clockMass (A v α κ : ℝ) (u : SeedPair) := gapMass A v α (contrast κ u)

theorem port_dispersion {A α : ℝ} (hA : 0 < A) (hs : 0 < Real.sin α)
    (v κ p : ℝ) (u : SeedPair) :
    Tendsto (fun h => measuredEnergy A v α κ u h p)
      (𝓝[>] (0:ℝ)) (𝓝 (bandEnergy A v α (contrast κ u) p)) := by
  rw [← contrast_ports]
  exact energy_limit (tick_slope α (portA κ u)) (tick_slope α (portB κ u))
    (by simp [tick]) (by simp [tick]) hs hA v p

theorem port_inertia {A v α κ : ℝ} {u : SeedPair}
    (hA : 0 < A) (hv : 0 < v) (ha : 0 < α) (ha' : 2*α < Real.pi) (hc : 0 < contrast κ u) :
    Tendsto (fun h => (deriv (deriv (measuredEnergy A v α κ u h)) 0)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (clockMass A v α κ u)) := by
  rw [clockMass,← contrast_ports]
  rw [← contrast_ports] at hc
  exact Matter_WalkGenerator_Bridge.inertia_from_geometry (tick_slope α (portA κ u))
    (tick_slope α (portB κ u)) (by simp [tick]) (by simp [tick]) ha ha' (sub_pos.mp hc) hA hv

theorem signal (κ h : ℝ) (u : SeedPair) :
    rest (splitEvolve κ [h] u) = visibility κ u * |Real.sin (h * contrast κ u)| := by
  rw [self_clock_law,visibility,contrast,List.sum_singleton,
    show h * Real.cos (2*κ) * blochX u / 2 = h * (Real.cos (2*κ) * blochX u / 2) by ring]
  ring

theorem slope_readout (κ : ℝ) (u : SeedPair) :
    Tendsto (fun h => rest (splitEvolve κ [h] u) / h) (𝓝[>] (0:ℝ))
      (𝓝 (visibility κ u * |contrast κ u|)) := by
  have hd : HasDerivAt (fun h => h * contrast κ u) (contrast κ u) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (contrast κ u)
  have he : Tendsto (fun h => Real.sin (h * contrast κ u) / h) (𝓝[>] (0:ℝ))
      (𝓝 (contrast κ u)) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.sin.tendsto_slope_zero_right
  refine (he.abs.const_mul (visibility κ u)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  simp only [signal,abs_div,abs_of_pos hh]
  ring

theorem calibrated_signal {κ : ℝ} {u : SeedPair} (hvis : visibility κ u ≠ 0) (A v α : ℝ) :
    Tendsto (fun h => A * (rest (splitEvolve κ [h] u) / h) / (visibility κ u * (v * Real.sin α)^2))
      (𝓝[>] (0:ℝ)) (𝓝 (clockMass A v α κ u)) := by
  have eq : A * (visibility κ u * |contrast κ u|) / (visibility κ u * (v * Real.sin α)^2) =
      clockMass A v α κ u := by
    rw [mul_left_comm A, mul_div_mul_left _ _ hvis]
    rfl
  rw [← eq]
  exact ((slope_readout κ u).const_mul A).div_const _

/-- Two operational estimates agree in the small-step limit. One uses the time
slope of the spinor invariant. The other uses spatial quasi-energy curvature. -/
theorem measurement_agreement {A v α κ : ℝ} {u : SeedPair}
    (hA : 0 < A) (hv : 0 < v) (ha : 0 < α) (ha' : 2*α < Real.pi)
    (hc : 0 < contrast κ u) (hvis : visibility κ u ≠ 0) :
    Tendsto (fun h => (deriv (deriv (measuredEnergy A v α κ u h)) 0)⁻¹ -
      A * (rest (splitEvolve κ [h] u) / h) / (visibility κ u * (v * Real.sin α)^2))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [sub_self] using (port_inertia hA hv ha ha' hc).sub (calibrated_signal hvis A v α)

theorem balanced_mass (A v α : ℝ) (u : SeedPair) :
    clockMass A v α (Real.pi/4) u = 0 := by
  simp [clockMass,gapMass,contrast,show 2*(Real.pi/4)=Real.pi/2 by ring]

/-- A nonzero probe where the invariant detector is blind at all times. -/
theorem invisible_example (h : ℝ) :
    rest (splitEvolve (Real.pi/6) [h] (1,1)) = 0 := by
  simp [signal,visibility]

theorem invisible_mass :
    clockMass 1 1 (Real.pi/4) (Real.pi/6) (1,1) = 1 := by
  have hx : blochX (1,1) = 2 := by norm_num [blochX]
  rw [clockMass,gapMass,contrast,hx,show 2*(Real.pi/6)=Real.pi/3 by ring,
      Real.cos_pi_div_three,Real.sin_pi_div_four]
  norm_num [div_pow]

theorem visible_mass :
    clockMass 1 1 (Real.pi/4) (Real.pi/6) (1,1/2) = 1/2 := by
  have hx : blochX (1,1/2) = 1 := by norm_num [blochX,Complex.star_def,div_eq_mul_inv]
  rw [clockMass,gapMass,contrast,hx,show 2*(Real.pi/6)=Real.pi/3 by ring,
      Real.cos_pi_div_three,Real.sin_pi_div_four]
  norm_num [div_pow]

theorem positive_visibility : 0 < visibility (Real.pi/6) (1,1/2) := by
  have hz : (1:ℂ)^2 - (1/2:ℂ)^2 ≠ 0 := by norm_num
  rw [visibility,show 2*(Real.pi/6)=Real.pi/3 by ring,Real.sin_pi_div_three]
  exact mul_pos (abs_pos.mpr (by positivity)) (norm_pos_iff.mpr hz)

/-- The state-dependent part of the inertia is bounded at fixed input
intensity. At saturation the two-path invariant has zero visibility. -/
theorem contrast_bound (κ : ℝ) (u : SeedPair) :
    |contrast κ u| ≤ |Real.cos (2*κ)| * normSq u / 2 := by
  have hn : 0 ≤ normSq u := by unfold normSq; positivity
  have hx : |blochX u| ≤ normSq u := by
    apply le_of_sq_le_sq _ hn
    rw [sq_abs,← polarized_shape]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [contrast,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr

theorem mass_bound {A : ℝ} (hA : 0 < A) (v α κ : ℝ) (u : SeedPair) :
    clockMass A v α κ u ≤
      A * (|Real.cos (2*κ)| * normSq u / 2) / (v * Real.sin α)^2 := by
  unfold clockMass gapMass
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (contrast_bound _ _) hA.le)
    (sq_nonneg _)

theorem maximal_contrast_blind {κ : ℝ} {u : SeedPair}
    (hc : Real.cos (2*κ) ≠ 0)
    (hs : |contrast κ u| = |Real.cos (2*κ)| * normSq u / 2) :
    visibility κ u = 0 := by
  rw [contrast,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have hx := mul_left_cancel₀ (abs_ne_zero.mpr hc)
    ((div_left_inj₀ (show (2:ℝ) ≠ 0 by norm_num)).mp hs)
  have he := congrArg (fun x : ℝ => x^2) hx
  simp only [sq_abs] at he
  have hz : ‖u.1^2-u.2^2‖^2 = 0 := by linarith [polarized_shape u]
  simp [visibility,sq_eq_zero_iff.mp hz]

theorem clock_rate {k : ℝ → ℝ} {dk t : ℝ} (hk : HasDerivAt k dk t) (u : SeedPair) :
    HasDerivAt (fun s => contrast (k s) u) (-Real.sin (2*k t) * dk * blochX u) t := by
  convert (((hk.const_mul 2).cos).mul_const (blochX u)).div_const 2 using 1
  · rfl
  ring

theorem power_of_split {A v : ℝ} {a k p : ℝ → ℝ} {da dk F t : ℝ}
    (u : SeedPair) (hA : 0 < A) (hn : contrast (k t) u ≠ 0)
    (ha : HasDerivAt a da t) (hk : HasDerivAt k dk t) (hp : HasDerivAt p F t) (hz : p t = 0) :
    HasDerivAt (fun s => bandEnergy A v (a s) (contrast (k s) u) (p s))
      (A * (contrast (k t) u / |contrast (k t) u|) * (-Real.sin (2*k t) * dk * blochX u)) t :=
  Matter_ChangingGeometry_Bridge.power_at_rest hA hn ha (clock_rate hk u) hp hz

end SeedCore.Bridges.Matter_ClockInertia_Bridge

import SeedCore.Bridges.Matter_BandMass_Bridge
import SeedCore.Bridges.Matter_Inertia_Bridge
import SeedCore.Bridges.Gravity_ClockRedshift_Bridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
For a differentiable family of half-cycles with common limiting angle α, the
slope difference of the two couplings generates the rest frequency. There is
no independent mass argument in the walk. The refinement variable h is the
time per full cycle, and v h is a cell length. A is the scale of action (ℏ in
the quantum readout). The twist is p h v / A, not the local Bloch vector.
Only this sector and this limit are being derived.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace SeedCore.Bridges.Matter_GeometricGap_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.Gravity_ClockRedshift_Bridge
open SeedCore.Bridges.Matter_BandMass_Bridge
open Filter Topology

variable {a b : ℝ → ℝ} {α da db : ℝ}

theorem sine_slope {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hz : f 0 = 0) :
    Tendsto (fun h => 2 * Real.sin (f h / 2) / h) (𝓝[>] (0:ℝ)) (𝓝 d) := by
  have hp := (((hf.div_const 2).sin).const_mul 2).tendsto_slope_zero_right
  simpa [hz,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hp

theorem sinc_formula (x : ℝ) : 2 * Real.sin (x/2) = Real.sinc (x/2) * x := by
  by_cases h : x/2 = 0
  · rw [show x = 0 by linarith];simp
  · rw [Real.sinc_of_ne_zero h]
    have hx : x ≠ 0 := by intro hh; simp [hh] at h
    field_simp

theorem frequency_limit (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (ea : a 0 = α) (eb : b 0 = α) (hs : 0 < Real.sin α) (k : ℝ) :
    Tendsto (fun h => angle (a h) (b h) (h*k) / h)
      (𝓝[>] (0:ℝ)) (𝓝 (Real.sqrt ((da-db)^2 + Real.sin α ^ 2 * k^2))) := by
  let w := fun h => angle (a h) (b h) (h*k)
  have ta : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 α) := ea ▸ ha.continuousAt.continuousWithinAt
  have tb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 α) := eb ▸ hb.continuousAt.continuousWithinAt
  have tp : Tendsto (fun h => h*k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have tid : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tid.mul_const k
  have ca := (Real.continuous_cos.tendsto _).comp ta
  have cb := (Real.continuous_cos.tendsto _).comp tb
  have sa := (Real.continuous_sin.tendsto _).comp ta
  have sb := (Real.continuous_sin.tendsto _).comp tb
  have cp := (Real.continuous_cos.tendsto _).comp tp
  have ht := (ca.mul cb).add ((sa.mul sb).mul cp)
  have tw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Real.cos α * Real.cos α + Real.sin α * Real.sin α * Real.cos 0 = 1 := by
      rw [Real.cos_zero,mul_one,← sq,← sq,Real.cos_sq_add_sin_sq]
    rw [hc] at ht
    simpa only [Real.arccos_one,Function.comp_def,w,angle,halfTrace] using (Real.continuous_arccos.tendsto 1).comp ht
  have tu : Tendsto (fun h => Real.sinc (w h / 2)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have td := tw.div_const 2
    rw [zero_div] at td
    simpa only [Real.sinc_zero,Function.comp_def] using (Real.continuous_sinc.tendsto 0).comp td
  have hd := sine_slope (ha.sub hb) (by simp [ea,eb])
  have hk := sine_slope ((hasDerivAt_id' (0:ℝ)).mul_const k) (by simp)
  rw [one_mul] at hk
  have ts : Tendsto (fun h => Real.sin (a h) * Real.sin (b h)) (𝓝[>] (0:ℝ))
      (𝓝 (Real.sin α ^ 2)) := by rw [sq];exact sa.mul sb
  have t := ((hd.pow 2).add (ts.mul (hk.pow 2))).div (tu.pow 2) (by norm_num)
  rw [one_pow,div_one] at t
  refine ((Real.continuous_sqrt.tendsto _).comp t).congr' ?_
  filter_upwards [ts.eventually (lt_mem_nhds (pow_pos hs 2)),
    tu.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),self_mem_nhdsWithin] with h hh hu hp
  change 0 < h at hp
  change 0 < Real.sinc (w h / 2) at hu
  have hw : 0 ≤ w h := Real.arccos_nonneg _
  have hw' := difference_dispersion (a h) (b h) (h*k) hh.le
  change (2 * Real.sin (w h / 2))^2 = _ at hw'
  rw [sinc_formula (w h),mul_pow] at hw'
  change Real.sqrt (((2 * Real.sin ((a h - b h)/2) / h)^2 +
    Real.sin (a h) * Real.sin (b h) * (2 * Real.sin (h*k/2) / h)^2) /
    Real.sinc (w h / 2)^2) = w h / h
  rw [div_pow,div_pow,← mul_div_assoc,← add_div,← hw',div_right_comm,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hu.ne'),← div_pow,Real.sqrt_sq (div_nonneg hw hp.le)]

def bandEnergy (A v α ν p : ℝ) :=
  Real.sqrt ((A * ν)^2 + (v * Real.sin α)^2 * p^2)

def gapMass (A v α ν : ℝ) := A * |ν| / (v * Real.sin α)^2

theorem energy_limit (ha : HasDerivAt a da 0) (hb : HasDerivAt b db 0)
    (ea : a 0 = α) (eb : b 0 = α) (hs : 0 < Real.sin α) {A : ℝ} (hA : 0 < A) (v p : ℝ) :
    Tendsto (fun h => A * (angle (a h) (b h) (h*(v*p/A)) / h))
      (𝓝[>] (0:ℝ)) (𝓝 (bandEnergy A v α (da-db) p)) := by
  have he : bandEnergy A v α (da-db) p =
      A * Real.sqrt ((da-db)^2 + Real.sin α ^ 2 * (v*p/A)^2) := by
    rw [bandEnergy,show (A * (da-db))^2 + (v * Real.sin α)^2 * p^2 =
      A^2 * ((da-db)^2 + Real.sin α ^ 2 * (v*p/A)^2) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hA.le]
  rw [he]
  exact (frequency_limit ha hb ea eb hs _).const_mul A

theorem rest_energy {A v : ℝ} (hA : 0 < A) (hv : 0 < v) (hs : 0 < Real.sin α) (ν : ℝ) :
    bandEnergy A v α ν 0 = gapMass A v α ν * (v * Real.sin α)^2 := by
  rw [bandEnergy,gapMass,div_mul_cancel₀ _ (by positivity)]
  simp [Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hA]

/-- At fixed nonzero ν the inverse curvature of the emergent dispersion is the
same mass. This is obtained after taking the limit, not by exchanging derivatives. -/
theorem inverse_curvature {A v ν : ℝ} (hA : 0 < A) (hv : 0 < v) (hs : 0 < Real.sin α)
    (hn : ν ≠ 0) :
    (deriv (deriv (bandEnergy A v α ν)) 0)⁻¹ = gapMass A v α ν := by
  let σ : Matter_Inertia_Bridge.Units := ⟨A,v * Real.sin α,hA,mul_pos hv hs⟩
  let u := (![(1,0),(0,((|ν|/2 : ℝ) : ℂ))] : Fin 2 → SeedPair)
  have hu : Matter_InvariantMass_Bridge.rest u = |ν| := by
    dsimp only [u]
    rw [Matter_InvariantMass_Bridge.two_channels]
    simp only [canonicalWedge,one_mul,zero_mul,sub_zero,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |ν| / 2)]
    ring
  have h : bandEnergy A v α ν = Matter_Inertia_Bridge.shell σ u := by
    funext p
    simp only [bandEnergy,Matter_Inertia_Bridge.shell,σ,hu,mul_pow,sq_abs]
  rw [h,Matter_Inertia_Bridge.inverse_curvature σ u (by rw [hu];exact abs_pos.mpr hn),
      Matter_Inertia_Bridge.mass,hu]
  rfl

/-- The pre-existing redshift clock is a possible law for the coupling. -/
def geometricAngle (w φ : ℝ → ℝ) (h : ℝ) := w h * clockTempo (φ h)

theorem angle_slope {w φ : ℝ → ℝ} {dw dφ : ℝ} (hw : HasDerivAt w dw 0)
    (hφ : HasDerivAt φ dφ 0) :
    HasDerivAt (geometricAngle w φ) (dw * clockTempo (φ 0) - geometricAngle w φ 0 * dφ) 0 := by
  convert hw.mul (hφ.neg.exp) using 1
  · rfl
  simp only [geometricAngle,clockTempo,Pi.neg_apply]
  ring

theorem redshift_limit {w φ ψ : ℝ → ℝ} {dw dφ dψ : ℝ}
    (hw : HasDerivAt w dw 0) (hφ : HasDerivAt φ dφ 0) (hψ : HasDerivAt ψ dψ 0)
    (hc : φ 0 = ψ 0) (hs : 0 < Real.sin (geometricAngle w φ 0))
    {A : ℝ} (hA : 0 < A) (v p : ℝ) :
    Tendsto (fun h => A * (angle (geometricAngle w φ h) (geometricAngle w ψ h) (h*(v*p/A)) / h))
      (𝓝[>] (0:ℝ)) (𝓝 (bandEnergy A v (geometricAngle w φ 0)
        (geometricAngle w φ 0 * (dψ-dφ)) p)) := by
  have he : geometricAngle w ψ 0 = geometricAngle w φ 0 := by simp [geometricAngle,hc]
  have h := energy_limit (angle_slope hw hφ) (angle_slope hw hψ) rfl he hs hA v p
  rwa [he,← hc,show dw * clockTempo (φ 0) - geometricAngle w φ 0 * dφ -
      (dw * clockTempo (φ 0) - geometricAngle w φ 0 * dψ) =
      geometricAngle w φ 0 * (dψ-dφ) by ring] at h

end SeedCore.Bridges.Matter_GeometricGap_Bridge

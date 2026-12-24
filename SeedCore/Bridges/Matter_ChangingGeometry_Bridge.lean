import SeedCore.Bridges.Matter_WalkGenerator_Bridge

/-!
Here t denotes a physical evolution parameter. It is distinct from h, the mesh
parameter in the derivation of the band. Each time slice is evaluated in the
positive limiting band. Following this instantaneous band, and the identification
of an applied force with the rate of change of its momentum, are hypotheses.
Transitions between bands are not controlled by these kinematic identities.
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace SeedCore.Bridges.Matter_ChangingGeometry_Bridge
open SeedCore.Bridges.Matter_GeometricGap_Bridge
open SeedCore

variable {A v α ν p : ℝ}

def speed (A v α ν p : ℝ) :=
  (v * Real.sin α)^2 * p / bandEnergy A v α ν p

theorem energy_positive (hA : 0 < A) (hn : ν ≠ 0) (v α p : ℝ) :
    0 < bandEnergy A v α ν p := by
  apply Real.sqrt_pos.mpr
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hA.ne' hn))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem speed_is_derivative (hA : 0 < A) (hn : ν ≠ 0) (v α p : ℝ) :
    HasDerivAt (bandEnergy A v α ν) (speed A v α ν p) p := by
  have hn' := Real.sqrt_pos.mp (energy_positive hA hn v α p)
  have he := ((((hasDerivAt_id' p).pow 2).const_mul ((v*Real.sin α)^2)).const_add
    ((A*ν)^2)).sqrt hn'.ne'
  convert he using 1
  · rfl
  simp only [speed,bandEnergy,Pi.pow_apply]
  ring

variable {a n k : ℝ → ℝ} {da dn force t : ℝ}

/-- The extra contribution to the rate of change of energy is explicit. -/
def geometricPower (A v α ν p da dn : ℝ) :=
  (A^2*ν*dn + v^2*Real.sin α*Real.cos α*da*p^2) / bandEnergy A v α ν p

theorem power_balance (hA : 0 < A) (hn : n t ≠ 0)
    (ha : HasDerivAt a da t) (hd : HasDerivAt n dn t) (hp : HasDerivAt k force t) :
    HasDerivAt (fun s => bandEnergy A v (a s) (n s) (k s))
      (force * speed A v (a t) (n t) (k t) +
        geometricPower A v (a t) (n t) (k t) da dn) t := by
  have hn' := Real.sqrt_pos.mp (energy_positive hA hn v (a t) (k t))
  have he := (((hd.const_mul A).pow 2).add
    (((ha.sin.const_mul v).pow 2).mul (hp.pow 2))).sqrt hn'.ne'
  convert he using 1
  · rfl
  simp only [speed,bandEnergy,geometricPower,Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
  ring

/-- At rest the contribution from changing the propagation speed vanishes,
and work may still be done by changing the clock contrast. -/
theorem power_at_rest (hA : 0 < A) (hn : n t ≠ 0)
    (ha : HasDerivAt a da t) (hd : HasDerivAt n dn t) (hp : HasDerivAt k force t)
    (hz : k t = 0) :
    HasDerivAt (fun s => bandEnergy A v (a s) (n s) (k s))
      (A * (n t / |n t|) * dn) t := by
  have h := power_balance (v:=v) hA hn ha hd hp
  rw [hz] at h
  convert h using 1
  simp [speed,geometricPower,bandEnergy,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hA]
  field_simp

/-- At zero momentum the rate of change of speed is the rate of change of momentum
divided by the gap mass, even if both geometric parameters are time dependent. -/
theorem acceleration_at_rest (hA : 0 < A) (hv : 0 < v) (hs : 0 < Real.sin (a t))
    (hn : n t ≠ 0) (ha : HasDerivAt a da t) (hd : HasDerivAt n dn t)
    (hp : HasDerivAt k force t) (hz : k t = 0) :
    HasDerivAt (fun s => speed A v (a s) (n s) (k s))
      (force / gapMass A v (a t) (n t)) t := by
  have he := power_balance (v:=v) hA hn ha hd hp
  have hp' := energy_positive hA hn v (a t) (k t)
  have h := (((ha.sin.const_mul v).pow 2).mul hp).div he hp'.ne'
  convert h using 1
  · rfl
  simp only [Pi.pow_apply,Pi.mul_apply,hz,show (0:ℝ)^2=0 by norm_num,mul_zero,zero_add,add_zero,sub_zero,
    zero_mul,bandEnergy,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hA,gapMass]
  field_simp

/-- A common rescaling of clock contrast and propagation law can preserve the
inertial mass. This is the exact criterion, with no small-change assumption. -/
theorem same_mass_iff (hA : 0 < A) (hv : 0 < v) {β μ : ℝ} (ha : 0 < Real.sin α)
    (hb : 0 < Real.sin β) :
    gapMass A v α ν = gapMass A v β μ ↔ |ν| * Real.sin β ^ 2 = |μ| * Real.sin α ^ 2 := by
  unfold gapMass
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have he : (0:ℝ) < A * v^2 := by positivity
  conv_rhs => rw [← mul_right_inj' he.ne']
  ring_nf

open L0_Seed SeedCore.Bridges.Matter_WalkGenerator_Bridge

/-- Evaluate the square of the *derived* walk generator on any nonzero probe.
Its Rayleigh quotient has the same value independently of the probe direction. -/
def operatorEnergy (u : SeedPair) (A v α ν p : ℝ) :=
  let w := H α ν (v*p/A) (H α ν (v*p/A) u)
  Real.sqrt (A^2 * (star u.1*w.1 + star u.2*w.2).re / normSq u)

private theorem component (z : ℂ) (r : ℝ) :
    (star z * ((r:ℂ)*z)).re = r*‖z‖^2 := by
  rw [mul_left_comm, mul_comm (star z), Complex.star_def, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem operator_dispersion (hA : 0 < A) (u : SeedPair) (hu : 0 < normSq u)
    (v α ν p : ℝ) : operatorEnergy u A v α ν p = bandEnergy A v α ν p := by
  unfold operatorEnergy
  simp only [square_generator, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.add_re, component]
  rw [← mul_add, ← normSq, ← mul_assoc, mul_div_cancel_right₀ _ hu.ne']
  unfold bandEnergy
  congr 1
  field_simp

theorem power_from_generator (u : SeedPair) (hu : 0 < normSq u)
    (hA : 0 < A) (hn : n t ≠ 0) (ha : HasDerivAt a da t) (hd : HasDerivAt n dn t)
    (hp : HasDerivAt k force t) :
    HasDerivAt (fun s => operatorEnergy u A v (a s) (n s) (k s))
      (force * speed A v (a t) (n t) (k t) +
        geometricPower A v (a t) (n t) (k t) da dn) t := by
  simp_rw [operator_dispersion hA u hu]
  exact power_balance hA hn ha hd hp

end SeedCore.Bridges.Matter_ChangingGeometry_Bridge


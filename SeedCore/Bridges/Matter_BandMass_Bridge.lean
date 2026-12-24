import SeedCore.Bridges.Matter_SpatialMode_Bridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
The energy of this sector is a quasiphase per cycle, on the principal branch.
Its gap is a dynamical reading, distinct from the total spin invariant. The
curvature is measured with respect to a boundary twist in the Y direction.
There is no assertion of a gap in all other modes or of an absolute mass scale.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace SeedCore.Bridges.Matter_BandMass_Bridge
open SeedCore L0_Seed
open SeedCore.Bridges.Matter_SpatialMode_Bridge
open SeedCore.Bridges.Matter_InvariantMass_Bridge

def halfTrace (a b p : ℝ) :=
  Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos p

def angle (a b p : ℝ) := Real.arccos (halfTrace a b p)

def e₁ : SeedPair := (1,0)
def e₂ : SeedPair := (0,1)

theorem rot_cancel (p : ℝ) : rot (-p) * rot p = 1 := by
  have hh : (Real.cos p : ℂ)^2 + (Real.sin p : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq p
  simp only [rot,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  linear_combination hh - (Real.sin p : ℂ)^2 * Complex.I_sq

theorem shifted_wedge (b p : ℝ) (u v : SeedPair) :
    canonicalWedge (shifted b p u) (shifted b p v) = canonicalWedge u v := by
  have h : (Real.cos b : ℂ)^2 + (Real.sin b : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq b
  have hdet : (Real.cos b : ℂ)^2 - Complex.I^2 * (Real.sin b : ℂ)^2 * (rot (-p) * rot p) = 1 := by
    rw [Complex.I_sq,rot_cancel,mul_one,neg_one_mul,sub_neg_eq_add,h]
  have hscale := congrArg (fun z => z * canonicalWedge u v) hdet
  unfold canonicalWedge at hscale ⊢
  unfold shifted
  linear_combination hscale

theorem symbol_det (a b p : ℝ) :
    canonicalWedge (symbol a b p e₁) (symbol a b p e₂) = 1 := by
  rw [symbol,symbol,shifted_wedge,Q_preserves_wedge]
  simp [canonicalWedge,e₁,e₂]

theorem symbol_trace (a b p : ℝ) :
    (symbol a b p e₁).1 + (symbol a b p e₂).2 = 2 * (halfTrace a b p : ℂ) := by
  simp only [symbol,shifted,Q,e₁,e₂,rot,halfTrace,Real.cos_neg,Real.sin_neg,
    Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -2 * (Real.sin a : ℂ) * (Real.sin b : ℂ) * (Real.cos p : ℂ) * Complex.I_sq

theorem symbol_as_matrix (a b p : ℝ) (u : SeedPair) :
    symbol a b p u = linearStep (symbol a b p e₁).1 (symbol a b p e₂).1
      (symbol a b p e₁).2 (symbol a b p e₂).2 u := by
  apply Prod.ext <;> simp only [symbol,shifted,Q,e₁,e₂,linearStep] <;> ring

private theorem kernel_criterion (a b c d : ℂ) :
    (∃ u : SeedPair, u ≠ 0 ∧ linearStep a b c d u = 0) ↔ a*d-b*c = 0 := by
  constructor
  · rintro ⟨⟨x,y⟩,hne,h⟩
    have h₁ : a*x+b*y=0 := congrArg Prod.fst h
    have h₂ : c*x+d*y=0 := congrArg Prod.snd h
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hne (Prod.ext hx hy)
      apply mul_right_cancel₀ hy
      linear_combination a * h₂ - c * h₁
    · apply mul_right_cancel₀ hx
      linear_combination d * h₁ - b * h₂
  · intro h
    by_cases hp : (b,-a) = (0 : SeedPair)
    · have hb : b = 0 := congrArg Prod.fst hp
      have ha : a = 0 := neg_eq_zero.mp (congrArg Prod.snd hp)
      by_cases hq : (d,-c) = (0 : SeedPair)
      · have hc : c = 0 := neg_eq_zero.mp (congrArg Prod.snd hq)
        exact ⟨(1,0),by simp, by simp [linearStep,ha,hc]⟩
      · exact ⟨(d,-c),hq,Prod.ext (by simp [linearStep,ha,hb]) (by simp [linearStep];ring)⟩
    · refine ⟨(b,-a),hp,Prod.ext ?_ ?_⟩
      · simp only [linearStep,Prod.fst_zero]; ring
      · simp only [linearStep,Prod.snd_zero]; linear_combination -h

theorem eigenvalue_iff (a b p : ℝ) (z : ℂ) :
    (∃ u : SeedPair, u ≠ 0 ∧ symbol a b p u = z • u) ↔
      z^2 - 2 * (halfTrace a b p : ℂ) * z + 1 = 0 := by
  let v := symbol a b p e₁
  let w := symbol a b p e₂
  have hm (u : SeedPair) :
      symbol a b p u - z • u = linearStep (v.1-z) w.1 v.2 (w.2-z) u := by
    conv_lhs => lhs; rw [symbol_as_matrix]
    apply Prod.ext <;> simp only [v,w,linearStep,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> ring
  have ht : v.1+w.2 = 2 * (halfTrace a b p : ℂ) := symbol_trace a b p
  have hd : canonicalWedge v w = 1 := symbol_det a b p
  unfold canonicalWedge at hd
  have he : z^2 - 2 * (halfTrace a b p : ℂ) * z + 1 = (v.1-z)*(w.2-z)-w.1*v.2 := by
    linear_combination z*ht - hd
  rw [he,← kernel_criterion]
  exact exists_congr fun u => and_congr_right fun _ => by rw [← hm,sub_eq_zero]

theorem rot_equation (t : ℝ) : rot t ^ 2 + 1 = 2 * (Real.cos t : ℂ) * rot t := by
  have hh : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  unfold rot
  linear_combination (Real.sin t : ℂ)^2 * Complex.I_sq - hh

theorem cosine_criterion (a b p t : ℝ) :
    (∃ u : SeedPair, u ≠ 0 ∧ symbol a b p u = rot t • u) ↔ Real.cos t = halfTrace a b p := by
  have hn : rot t ≠ 0 := fun h => by simpa [h] using rot_cancel t
  rw [eigenvalue_iff,show rot t^2 - 2 * (halfTrace a b p : ℂ) * rot t + 1 =
    (2 * rot t) * ((Real.cos t : ℂ) - (halfTrace a b p : ℂ)) by
      linear_combination rot_equation t]
  rw [mul_eq_zero,or_iff_right (mul_ne_zero (by norm_num) hn),sub_eq_zero,Complex.ofReal_inj]

theorem mode_iff (a b p t : ℝ) :
    (∃ u : SeedPair, u ≠ 0 ∧ modulated a b p (wave 1 u) = rot t • wave 1 u) ↔
      Real.cos t = halfTrace a b p := by
  rw [← cosine_criterion]
  exact exists_congr fun u => and_congr_right fun _ => by
    rw [spatial_reduction,← wave_scale,faithful.eq_iff]

theorem trace_bounds (a b p : ℝ) (hs : 0 ≤ Real.sin a * Real.sin b) :
    Real.cos (a+b) ≤ halfTrace a b p ∧ halfTrace a b p ≤ Real.cos (a-b) := by
  rw [halfTrace,Real.cos_add,Real.cos_sub]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos p) hs]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one p) hs]

theorem mode_exists (a b p : ℝ) (hs : 0 ≤ Real.sin a * Real.sin b) :
    ∃ u : SeedPair, u ≠ 0 ∧ modulated a b p (wave 1 u) = rot (angle a b p) • wave 1 u := by
  obtain ⟨hl,hu⟩ := trace_bounds a b p hs
  rw [mode_iff,angle,Real.cos_arccos ((Real.neg_one_le_cos _).trans hl)
    (hu.trans (Real.cos_le_one _))]

theorem centre_trace (a b : ℝ) : halfTrace a b 0 = Real.cos (a-b) := by
  simp [halfTrace,Real.cos_sub]

theorem rest_angle (a b : ℝ) (hd : |a-b| ≤ Real.pi) : angle a b 0 = |a-b| := by
  rw [angle,centre_trace,← Real.cos_abs (a-b),Real.arccos_cos (abs_nonneg _) hd]

theorem band_minimum (a b p : ℝ) (hd : |a-b| ≤ Real.pi) (hs : 0 ≤ Real.sin a * Real.sin b) :
    |a-b| ≤ angle a b p := by
  rw [← rest_angle a b hd,angle,angle,centre_trace]
  exact Real.arccos_le_arccos (trace_bounds a b p hs).2

theorem difference_dispersion (a b p : ℝ) (hs : 0 ≤ Real.sin a * Real.sin b) :
    (2 * Real.sin (angle a b p / 2))^2 =
    (2 * Real.sin ((a-b)/2))^2 + Real.sin a * Real.sin b * (2 * Real.sin (p/2))^2 := by
  obtain ⟨hl,hu⟩ := trace_bounds a b p hs
  have h : Real.cos (angle a b p) = halfTrace a b p :=
    Real.cos_arccos ((Real.neg_one_le_cos _).trans hl) (hu.trans (Real.cos_le_one _))
  have trig (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul' (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (x/2)]
  rw [trig,halfTrace,trig p] at h
  have hc := (Real.cos_sub a b).symm.trans (trig (a-b))
  linarith

/-- A nonzero quasiphase on a mode for which the spinor invariant is zero. -/
theorem distinct_readings (a b : ℝ) (hd : |a-b| ≤ Real.pi) (hne : a ≠ b) :
    angle a b 0 ≠ rest (wave 1 (1,1)) := by
  rw [rest_angle a b hd,spin_invariant_zero]
  exact (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'

theorem centre_mode (a b : ℝ) :
    modulated a b 0 (wave 1 (1,1)) = rot (a-b) • wave 1 (1,1) := by
  rw [spatial_reduction,at_centre,← wave_scale]
  congr 1
  apply Prod.ext <;> simp [Q,rot,add_comm]

theorem nonzero_centre_mode : wave 1 (1,1) ≠ 0 := by
  intro h
  have hh := congrArg (fun f => (f (SeedCore.Bridges.TDM240_CoexistingSites_Discharge.slot240Equiv
    (0,0,0))).1) h
  simp [wave_at,zStripe,yProfile] at hh

def speed (a b p : ℝ) :=
  Real.sin a * Real.sin b * Real.sin p / Real.sqrt (1 - halfTrace a b p ^ 2)

def bandInertia (a b : ℝ) := Real.sin (a-b) / (Real.sin a * Real.sin b)

variable {a b : ℝ}

theorem derivative_trace (a b p : ℝ) :
    HasDerivAt (halfTrace a b) (Real.sin a * Real.sin b * -Real.sin p) p :=
  ((Real.hasDerivAt_cos p).const_mul (Real.sin a * Real.sin b)).const_add (Real.cos a * Real.cos b)

theorem regular_band (hb : 0 < b) (hab : b < a) (hu : a + b < Real.pi) (p : ℝ) :
    -1 < halfTrace a b p ∧ halfTrace a b p < 1 := by
  have hs := mul_pos (Real.sin_pos_of_pos_of_lt_pi (hb.trans hab) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi hb (by linarith))
  obtain ⟨hl,hr⟩ := trace_bounds a b p hs.le
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ a+b) le_rfl hu
  have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    (by linarith : a-b ≤ Real.pi) (sub_pos.mpr hab)
  rw [Real.cos_pi] at h₁
  rw [Real.cos_zero] at h₂
  exact ⟨h₁.trans_le hl,hr.trans_lt h₂⟩

theorem velocity_law (hb : 0 < b) (hab : b < a) (hu : a + b < Real.pi) (p : ℝ) :
    HasDerivAt (angle a b) (speed a b p) p := by
  obtain ⟨hl,hr⟩ := regular_band hb hab hu p
  have h := (Real.hasDerivAt_arccos hl.ne' hr.ne).comp p (derivative_trace a b p)
  convert h using 1
  · rfl
  unfold speed
  ring

theorem zero_speed (a b : ℝ) : speed a b 0 = 0 := by simp [speed]

theorem slope_at_zero (hb : 0 < b) (hab : b < a) (hu : a + b < Real.pi) :
    HasDerivAt (speed a b) (bandInertia a b)⁻¹ 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith)
  have hc : 1 - halfTrace a b 0 ^ 2 = Real.sin (a-b) ^ 2 := by
    rw [centre_trace]
    linarith [Real.sin_sq_add_cos_sq (a-b)]
  have hn : 1 - halfTrace a b 0 ^ 2 ≠ 0 := by rw [hc]; positivity
  have hq : Real.sqrt (1-halfTrace a b 0 ^ 2) ≠ 0 := by rw [hc,Real.sqrt_sq hs.le];exact hs.ne'
  have ha := (Real.hasDerivAt_sin 0).const_mul (Real.sin a * Real.sin b)
  have hd := (((derivative_trace a b 0).pow 2).const_sub 1).sqrt hn
  convert ha.div hd hq using 1
  · rfl
  simp only [Pi.pow_apply, hc, Real.sqrt_sq hs.le,Real.sin_zero,Real.cos_zero,bandInertia,
    mul_one,mul_zero,zero_mul,sub_zero, inv_div]
  field_simp

theorem measured_inertia (hb : 0 < b) (hab : b < a) (hu : a + b < Real.pi) :
    (deriv (deriv (angle a b)) 0)⁻¹ = bandInertia a b := by
  rw [show deriv (angle a b) = speed a b from funext (fun p =>
    (velocity_law hb hab hu p).deriv), (slope_at_zero hb hab hu).deriv,inv_inv]

theorem inertia_cosines (a b : ℝ) :
    bandInertia a b = Real.sin (a-b) / ((Real.cos (a-b) - Real.cos (a+b)) / 2) := by
  rw [bandInertia,Real.cos_sub,Real.cos_add]
  congr 1
  ring

/-- Two geometries with the same central gap and different momentum response. -/
theorem equal_gap_example : angle (Real.pi/4) (Real.pi/12) 0 =
    angle (Real.pi/3) (Real.pi/6) 0 := by
  rw [angle,angle,centre_trace,centre_trace,show Real.pi/4-Real.pi/12=Real.pi/3-Real.pi/6 by ring]

theorem unequal_inertia_example :
    bandInertia (Real.pi/3) (Real.pi/6) < bandInertia (Real.pi/4) (Real.pi/12) := by
  rw [inertia_cosines,inertia_cosines,show Real.pi/3-Real.pi/6=Real.pi/6 by ring,
    show Real.pi/4-Real.pi/12=Real.pi/6 by ring, show Real.pi/3+Real.pi/6=Real.pi/2 by ring,
    show Real.pi/4+Real.pi/12=Real.pi/3 by ring,Real.cos_pi_div_two,Real.cos_pi_div_three]
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi/6) (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi)
    (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at h
  exact div_lt_div_of_pos_left (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])) (by linarith) (by linarith)

end SeedCore.Bridges.Matter_BandMass_Bridge

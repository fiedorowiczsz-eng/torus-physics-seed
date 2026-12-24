import SeedCore.Bridges.Matter_WalkGenerator_Bridge
import SeedCore.Bridges.Book_LekcjaModulo_CircleBridge

/-!
Test the same Y band against two independent transverse boundary twists.
The branch with opposite X and Z signs has a saddle at zero twist. Its
continuum dispersion is independent of both transverse momenta. This is
a property of the separable walk, not a result about all possible walks.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace SeedCore.Bridges.Matter_ThreeAxisBand_Bridge
open SeedCore L0_Seed L2_Memory240
open SeedCore.Bridges.TDM240_CoexistingSites_Discharge
open SeedCore.Bridges.TDM240_CoupledEcho_VacuumBridge
open SeedCore.Bridges.TDM240_ThreeAxisGaugeEcho_Bridge
open SeedCore.Bridges.TDM240_GlobalTransport_Bridge
open SeedCore.Bridges.Book_LekcjaModulo_CircleBridge (rot_add)
open SeedCore.Bridges.Matter_SpatialMode_Bridge
open SeedCore.Bridges.Matter_BandMass_Bridge
open SeedCore.Bridges.Matter_GeometricGap_Bridge
open Filter Topology

def cell (u : SeedPair) (i : ℕ) : ℂ := if i % 2 = 0 then u.1 else u.2
def twist (p : ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then -p else p
def xTwist (p : ℝ) (s : Box240) := twist p s.1.val
def zTwist (p : ℝ) (s : Box240) := twist p s.2.2.val

def mode (u v w : SeedPair) : Frame := fun s =>
  let x := slot240Equiv.symm s
  (cell u x.1.val * yProfile v x.2.1 * cell w x.2.2.val, 0)

def walk (a b x y z : ℝ) (f : Frame) : Frame :=
  let e := tdm3AxisGaugeEchoStep 0 a noPhase noPhase noPhase f
  let fx := tdmAxisStep partnerOddX b (xTwist x) e
  let fy := tdmAxisStep partnerOddY b (yTwist y) fx
  tdmAxisStep partnerOddZ b (zTwist z) fy

theorem central_slice (a b y : ℝ) (f : Frame) : walk a b 0 y 0 f = modulated a b y f := by
  have hx : xTwist 0 = noPhase := by funext s; simp [xTwist,noPhase,twist]
  have hz : zTwist 0 = noPhase := by funext s; simp [zTwist,noPhase,twist]
  rw [walk,hx,hz]
  rfl

theorem mode_at (u v w : SeedPair) (s : Box240) :
    mode u v w (slot240Equiv s) =
      (cell u s.1.val * yProfile v s.2.1 * cell w s.2.2.val, 0) := by
  simp [mode]

theorem central_profile (v : SeedPair) : mode (1,1) v (1,-1) = wave 1 v := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  rw [mode_at,wave_at]
  fin_cases k <;> simp [cell,zStripe]

theorem mode_nonzero {u v w : SeedPair} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    mode u v w ≠ 0 := by
  have x : ∃ i : Fin 6, cell u i.val ≠ 0 := by
    by_cases h : u.1 = 0
    · exact ⟨1,fun k => hu (Prod.ext h k)⟩
    exact ⟨0,h⟩
  have y : ∃ j : Fin 4, yProfile v j ≠ 0 := by
    by_cases h : v.1 = 0
    · exact ⟨1,fun k => hv (Prod.ext h k)⟩
    exact ⟨0,h⟩
  have z : ∃ k : Fin 10, cell w k.val ≠ 0 := by
    by_cases h : w.1 = 0
    · exact ⟨1,fun k => hw (Prod.ext h k)⟩
    exact ⟨0,h⟩
  obtain ⟨i,hi⟩ := x
  obtain ⟨j,hj⟩ := y
  obtain ⟨k,hk⟩ := z
  intro h
  have e := congrArg (fun f : Frame => (f (slot240Equiv (i,j,k))).1) h
  rw [mode_at] at e
  exact mul_ne_zero (mul_ne_zero hi hj) hk e

theorem mode_scale (c d e : ℂ) (u v w : SeedPair) :
    mode (c • u) (d • v) (e • w) = (c*d*e) • mode u v w := by
  have linear (s : ℂ) (t : SeedPair) (i : ℕ) : cell (s • t) i = s * cell t i := by
    unfold cell
    split <;> rfl
  have pl (i : Fin 4) : yProfile (d • v) i = d * yProfile v i := by
    fin_cases i <;> simp [yProfile]
  funext s
  obtain ⟨x,rfl⟩ := slot240Equiv.surjective s
  simp only [Pi.smul_apply,mode_at,linear,pl,Prod.smul_mk,smul_eq_mul,mul_zero]
  congr 1
  ring

theorem first_x (a : ℝ) (u v w : SeedPair) :
    tdmAxisStep partnerX a noPhase (mode u v w) = mode (Q a u) v w := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,mode_at,partnerX,gaugePairMix,noPhase,
    show rot 0 = 1 by simp [rot],one_mul,mul_zero,add_zero]
  generalize cell w k.val = C
  fin_cases i <;> norm_num [cell,flipEvenPair6,Q] <;> ring

theorem first_y (a : ℝ) (u v w : SeedPair) :
    tdmAxisStep partnerY a noPhase (mode u v w) = mode u (Q a v) w := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,mode_at,partnerY,gaugePairMix,noPhase,
    show rot 0 = 1 by simp [rot],one_mul,mul_zero,add_zero]
  fin_cases j <;> simp [yProfile,flipEvenPair4,Q] <;> ring

theorem first_z (a : ℝ) (u v w : SeedPair) :
    tdmAxisStep partnerZ a noPhase (mode u v w) = mode u v (Q a w) := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,mode_at,partnerZ,gaugePairMix,noPhase,
    show rot 0 = 1 by simp [rot],one_mul,mul_zero,add_zero]
  generalize cell u i.val = C
  fin_cases k <;> norm_num [cell,flipEvenPair10,Q] <;> ring

theorem second_x (b p : ℝ) (u v w : SeedPair) :
    tdmAxisStep partnerOddX b (xTwist p) (mode u v w) = mode (shifted (-b) p u) v w := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,mode_at,partnerOddX,gaugePairMix,mul_zero,add_zero]
  generalize cell w k.val = C
  fin_cases i <;> norm_num [xTwist,twist,cell,flipOddPair6,shifted] <;> ring

theorem second_y (b p : ℝ) (u v w : SeedPair) :
    tdmAxisStep partnerOddY b (yTwist p) (mode u v w) = mode u (shifted b p v) w := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,mode_at,partnerOddY,gaugePairMix,mul_zero,add_zero]
  fin_cases j <;> simp [yTwist,yProfile,flipOddPair4,shifted] <;> ring

theorem second_z (b p : ℝ) (u v w : SeedPair) :
    tdmAxisStep partnerOddZ b (zTwist p) (mode u v w) = mode u v (shifted (-b) p w) := by
  funext s
  obtain ⟨⟨i,j,k⟩,rfl⟩ := slot240Equiv.surjective s
  simp only [tdmAxisStep,Equiv.symm_apply_apply,mode_at,partnerOddZ,gaugePairMix,mul_zero,add_zero]
  generalize cell u i.val = C
  fin_cases k <;> norm_num [zTwist,twist,cell,flipOddPair10,shifted] <;> ring

theorem product_law (a b x y z : ℝ) (u v w : SeedPair) :
    walk a b x y z (mode u v w) =
      mode (symbol a (-b) x u) (symbol a b y v) (symbol a (-b) z w) := by
  unfold walk tdm3AxisGaugeEchoStep
  simp only [Q_zero]
  rw [first_x,first_y,first_z,second_x,second_y,second_z]
  rfl


theorem walk_norm (a b x y z : ℝ) (f : Frame) :
    (∑ s : Box240, normSq (walk a b x y z f (slot240Equiv s))) =
    ∑ s : Box240, normSq (f (slot240Equiv s)) := by
  have hx : ∀ s, xTwist x (partnerOddX s) = -xTwist x s := by
    rintro ⟨i,j,k⟩
    fin_cases i <;> norm_num [xTwist,twist,partnerOddX,flipOddPair6]
  have hz : ∀ s, zTwist z (partnerOddZ s) = -zTwist z s := by
    rintro ⟨i,j,k⟩
    fin_cases k <;> norm_num [zTwist,twist,partnerOddZ,flipOddPair10]
  have hn : ∀ s : Box240, noPhase s = -noPhase s := by simp [noPhase]
  change (∑ s : Box240, normSq (tdmAxisStep partnerOddZEquiv b (zTwist z)
    (tdmAxisStep partnerOddYEquiv b (yTwist y)
      (tdmAxisStep partnerOddXEquiv b (xTwist x)
        (tdm3AxisGaugeEchoStep 0 a noPhase noPhase noPhase f))) (slot240Equiv s))) = _
  rw [tdmAxisStep_conserves_norm partnerOddZEquiv partnerOddZ_involutive b (zTwist z) hz,
      tdmAxisStep_conserves_norm partnerOddYEquiv partnerOddY_involutive b (yTwist y) (twist_anti y),
      tdmAxisStep_conserves_norm partnerOddXEquiv partnerOddX_involutive b (xTwist x) hx]
  exact tdm3AxisGaugeEchoStep_conserves_total_norm 0 a noPhase noPhase noPhase hn hn hn f

/-- This is an unwrapped local eigenphase. Its exponential is the actual eigenvalue. -/
def branch (a b x y z : ℝ) := angle a (-b) x + angle a b y - angle a (-b) z

theorem oriented_traces (a b p : ℝ) :
    halfTrace a (-b) p = halfTrace a b (p+Real.pi) := by
  simp [halfTrace]

theorem angle_cos (a b p : ℝ) (hs : 0 ≤ Real.sin a * Real.sin b) :
    Real.cos (angle a b p) = halfTrace a b p := by
  obtain ⟨hl,hu⟩ := trace_bounds a b p hs
  exact Real.cos_arccos ((Real.neg_one_le_cos _).trans hl) (hu.trans (Real.cos_le_one _))

theorem transverse_cos (a b p : ℝ) (hs : 0 ≤ Real.sin a * Real.sin b) :
    Real.cos (angle a (-b) p) = halfTrace a (-b) p := by
  simpa only [angle, ← oriented_traces] using angle_cos a b (p+Real.pi) hs

theorem branch_eigenvalue (a b x y z : ℝ) (hs : 0 ≤ Real.sin a * Real.sin b) :
    ∃ f : Frame, f ≠ 0 ∧ walk a b x y z f = rot (branch a b x y z) • f := by
  obtain ⟨u,hu,eu⟩ := (cosine_criterion _ _ _ _).mpr (transverse_cos a b x hs)
  obtain ⟨v,hv,ev⟩ := (cosine_criterion _ _ _ _).mpr (angle_cos a b y hs)
  have eg := (Real.cos_neg (angle a (-b) z)).trans (transverse_cos a b z hs)
  obtain ⟨w,hw,ew⟩ := (cosine_criterion _ _ _ _).mpr eg
  refine ⟨mode u v w,mode_nonzero hu hv hw,?_⟩
  rw [product_law,eu,ev,ew,mode_scale,← rot_add,← rot_add,branch,sub_eq_add_neg]

theorem branch_slice (a b y : ℝ) : branch a b 0 y 0 = angle a b y := by
  unfold branch
  ring

theorem matches_mode (a b y : ℝ) (v : SeedPair) :
    walk a b 0 y 0 (mode (1,1) v (1,-1)) = wave 1 (symbol a b y v) := by
  rw [central_profile,central_slice,spatial_reduction]

variable {a b : ℝ}

theorem transverse_drop (hs : 0 < Real.sin a * Real.sin b) {p : ℝ}
    (hp : 0 < |p|) (hπ : |p| ≤ Real.pi) :
    angle a (-b) p < angle a (-b) 0 := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ hp
  rw [Real.cos_abs,Real.cos_zero] at hc
  apply Real.arccos_lt_arccos
  · rw [oriented_traces]
    exact (Real.neg_one_le_cos _).trans (trace_bounds a b _ hs.le).1
  · simp only [halfTrace,Real.sin_neg,Real.cos_zero]
    linarith [mul_lt_mul_of_pos_left hc hs]
  · rw [oriented_traces]
    exact (trace_bounds a b _ hs.le).2.trans (Real.cos_le_one _)

/-- The energy drops along X and rises along Z, for arbitrarily small twists. -/
theorem saddle (hs : 0 < Real.sin a * Real.sin b) {p : ℝ}
    (hp : 0 < |p|) (hπ : |p| ≤ Real.pi) :
    branch a b p 0 0 < branch a b 0 0 0 ∧ branch a b 0 0 0 < branch a b 0 0 p := by
  have h := transverse_drop hs hp hπ
  unfold branch
  constructor <;> linarith


theorem transverse_velocity (hb : 0 < b) (hab : b < a) (hu : a + b < Real.pi) (p : ℝ) :
    HasDerivAt (angle a (-b)) (speed a (-b) p) p := by
  have h := regular_band hb hab hu (p+Real.pi)
  rw [← oriented_traces] at h
  have d := (Real.hasDerivAt_arccos h.1.ne' h.2.ne).comp p (derivative_trace a (-b) p)
  convert d using 1
  · rfl
  unfold speed
  ring

theorem transverse_slope (hb : 0 < b) (hab : b < a) (hu : a + b < Real.pi) :
    HasDerivAt (speed a (-b)) (-(Real.sin a * Real.sin b / Real.sin (a+b))) 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) hu
  have hc : 1 - halfTrace a (-b) 0 ^ 2 = Real.sin (a+b) ^ 2 := by
    rw [centre_trace,sub_neg_eq_add]
    linarith [Real.sin_sq_add_cos_sq (a+b)]
  have hn : 1 - halfTrace a (-b) 0 ^ 2 ≠ 0 := by rw [hc]; positivity
  have hq : Real.sqrt (1-halfTrace a (-b) 0 ^ 2) ≠ 0 := by rw [hc,Real.sqrt_sq hs.le];exact hs.ne'
  have ha := (Real.hasDerivAt_sin 0).const_mul (Real.sin a * Real.sin (-b))
  have hd := (((derivative_trace a (-b) 0).pow 2).const_sub 1).sqrt hn
  convert ha.div hd hq using 1
  · rfl
  simp only [Pi.pow_apply,hc,Real.sqrt_sq hs.le,Real.sin_zero,Real.cos_zero,Real.sin_neg,
    mul_one,mul_zero,zero_mul,sub_zero]
  field_simp

def along (a b x y z t : ℝ) := branch a b (t*x) (t*y) (t*z)
def rate (a b x y z t : ℝ) :=
  speed a (-b) (t*x)*x + speed a b (t*y)*y - speed a (-b) (t*z)*z

theorem ray_derivative (hb : 0 < b) (hab : b < a) (hu : a+b < Real.pi) (x y z t : ℝ) :
    HasDerivAt (along a b x y z) (rate a b x y z t) t := by
  have d (k : ℝ) : HasDerivAt (fun r => r*k) k t := by simpa using (hasDerivAt_id' t).mul_const k
  exact (((transverse_velocity hb hab hu (t*x)).comp t (d x)).fun_add
    ((velocity_law hb hab hu (t*y)).comp t (d y))).fun_sub
    ((transverse_velocity hb hab hu (t*z)).comp t (d z))

/-- The diagonal second derivative along any line determines the Hessian.
There is no isotropic positive inertial coefficient on this branch. -/
theorem directional_curvature (hb : 0 < b) (hab : b < a) (hu : a+b < Real.pi) (x y z : ℝ) :
    deriv (deriv (along a b x y z)) 0 =
      Real.sin a * Real.sin b / Real.sin (a+b) * (z^2-x^2) +
      Real.sin a * Real.sin b / Real.sin (a-b) * y^2 := by
  have d (k : ℝ) : HasDerivAt (fun r => r*k) k 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const k
  have tr (k : ℝ) : HasDerivAt (fun t => speed a (-b) (t*k)*k)
      ((-(Real.sin a * Real.sin b / Real.sin (a+b)) * k) * k) 0 := by
    have hh := transverse_slope hb hab hu
    exact ((show HasDerivAt (speed a (-b)) (-(Real.sin a * Real.sin b / Real.sin (a+b))) ((0:ℝ)*k) by rw [zero_mul]; exact hh).comp 0 (d k)).mul_const k
  have mid : HasDerivAt (fun t => speed a b (t*y)*y) ((bandInertia a b)⁻¹*y*y) 0 := by
    have hh := slope_at_zero hb hab hu
    exact ((show HasDerivAt (speed a b) (bandInertia a b)⁻¹ ((0:ℝ)*y) by rw [zero_mul]; exact hh).comp 0 (d y)).mul_const y
  have h := (((tr x).fun_add mid).fun_sub (tr z)).deriv
  rw [show deriv (along a b x y z) = rate a b x y z from
    funext fun t => (ray_derivative hb hab hu x y z t).deriv]
  unfold rate
  rw [h,bandInertia,inv_div]
  ring

section Continuum
variable {f g : ℝ → ℝ} {α df dg : ℝ}

/-- The first-order contribution of a transverse mode is independent of the twist rate. -/
theorem transverse_rate (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (ef : f 0 = α) (eg : g 0 = α) (hl : 0 < α) (hu : 2*α < Real.pi) (k : ℝ) :
    HasDerivAt (fun h => angle (f h) (-(g h)) (h*k)) (df+dg) 0 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*α by linarith) hu
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*α) le_rfl hu
  have h₂ := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.le (by linarith : 0 < 2*α)
  rw [Real.cos_pi] at h₁
  rw [Real.cos_zero] at h₂
  let c := fun h => halfTrace (f h) (-(g h)) (h*k)
  have hc : c 0 = Real.cos (2*α) := by
    simp only [c,zero_mul,centre_trace,ef,eg,sub_neg_eq_add,two_mul]
  have dh : HasDerivAt c (-Real.sin (2*α) * (df+dg)) 0 := by
    have u := (hf.cos.mul hg.neg.cos).fun_add
      ((hf.sin.mul hg.neg.sin).mul ((hasDerivAt_id' (0:ℝ)).mul_const k).cos)
    convert u using 1
    · rfl
    simp only [Pi.neg_apply,ef,eg,Real.sin_neg,Real.cos_neg,zero_mul,Real.sin_zero,Real.cos_zero,Real.sin_two_mul]
    ring
  have d := (Real.hasDerivAt_arccos (show c 0 ≠ -1 by rw [hc];exact h₁.ne')
      (show c 0 ≠ 1 by rw [hc];exact h₂.ne)).comp 0 dh
  convert d using 1
  · rfl
  rw [hc,show 1-Real.cos (2*α)^2 = Real.sin (2*α)^2 by
    linarith [Real.sin_sq_add_cos_sq (2*α)],Real.sqrt_sq hs.le]
  field_simp

theorem three_axis_limit (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (ef : f 0 = α) (eg : g 0 = α) (hl : 0 < α) (hu : 2*α < Real.pi)
    {A : ℝ} (hA : 0 < A) (v x y z : ℝ) :
    Tendsto (fun h => A * (branch (f h) (g h) (h*(v*x/A)) (h*(v*y/A)) (h*(v*z/A)) / h))
      (𝓝[>] (0:ℝ)) (𝓝 (bandEnergy A v α (df-dg) y)) := by
  have ts := (transverse_rate hf hg ef eg hl hu (v*x/A)).sub
    (transverse_rate hf hg ef eg hl hu (v*z/A))
  have td : Tendsto (fun h => (angle (f h) (-(g h)) (h*(v*x/A)) -
      angle (f h) (-(g h)) (h*(v*z/A))) / h) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using ts.tendsto_slope_zero_right
  have h := (energy_limit hf hg ef eg (Real.sin_pos_of_pos_of_lt_pi hl (by linarith)) hA v y).add
    (td.const_mul A)
  rw [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards with t
  simp only [branch]
  ring

end Continuum
end SeedCore.Bridges.Matter_ThreeAxisBand_Bridge

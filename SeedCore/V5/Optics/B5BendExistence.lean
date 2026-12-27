import SeedCore.V5.Optics.B5BendRay

set_option autoImplicit false

/-!
# Construction of a complete arclength ray for every exterior branch

The longitudinal variable first determines arclength by a strictly monotone
quadrature. Its inverse, the deflection primitive and the two conserved
projections reconstruct a ray satisfying the original component equations.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

def travel (q : ℝ) : ℝ := ∫ u in (0 : ℝ)..q, b / slope n dn (E.radius u)

theorem travel_deriv (q : ℝ) :
    HasDerivAt E.travel (b / slope n dn (E.radius q)) q :=
  primitive_deriv (continuous_const.div E.slope_cont
    (fun u => (E.slope_pos (E.radius_gt u).le).ne')) q

theorem travel_bij : StrictMono E.travel ∧ Function.Surjective E.travel := by
  have h := increasing_onto (div_pos E.hb E.hi_pos) E.travel_deriv fun q =>
    div_le_div_of_nonneg_left E.hb.le (E.slope_pos (E.radius_gt q).le)
      (E.slopeBounds _ (E.radius_gt q).le).2
  exact ⟨h.1, h.2.2.2⟩

def coord : ℝ → ℝ := Function.invFun E.travel

theorem travel_coord (s : ℝ) : E.travel (E.coord s) = s :=
  Function.rightInverse_invFun E.travel_bij.2 s

theorem coord_travel (q : ℝ) : E.coord (E.travel q) = q :=
  Function.leftInverse_invFun E.travel_bij.1.injective q

@[simp] theorem coord_zero : E.coord 0 = 0 := by
  have h := E.coord_travel 0
  simpa only [travel, intervalIntegral.integral_same] using h

theorem coord_cont : Continuous E.coord := by
  have hm : Monotone E.coord := fun s t h =>
    E.travel_bij.1.le_iff_le.mp (by rw [E.travel_coord, E.travel_coord]; exact h)
  exact hm.continuous_of_surjective (Function.invFun_surjective E.travel_bij.1.injective)

theorem coord_deriv (s : ℝ) :
    HasDerivAt E.coord (slope n dn (E.radius (E.coord s)) / b) s := by
  have h := E.slope_pos (E.radius_gt (E.coord s)).le
  refine HasDerivAt.congr_deriv
    (HasDerivAt.of_local_left_inverse E.coord_cont.continuousAt (E.travel_deriv (E.coord s))
      (div_pos E.hb h).ne' (Eventually.of_forall E.travel_coord)) ?_
  rw [inv_div]

def dist (s : ℝ) : ℝ := E.radius (E.coord s)

theorem dist_gt (s : ℝ) : E.cut < E.dist s := E.radius_gt _

theorem dist_pos (s : ℝ) : 0 < E.dist s := E.radius_pos _

theorem dist_eq (s : ℝ) : E.dist s * n (E.dist s) = b * scale (E.coord s) :=
  E.radial_eq _

theorem dist_deriv (s : ℝ) : HasDerivAt E.dist (E.coord s / scale (E.coord s)) s := by
  refine ((E.radius_deriv _).comp s (E.coord_deriv s)).congr_deriv ?_
  field_simp [E.hb.ne', (E.slope_pos (E.radius_gt (E.coord s)).le).ne']

def pathPhase (s : ℝ) : ℝ := E.phase (E.coord s)

theorem pathPhase_deriv (s : ℝ) : HasDerivAt E.pathPhase
    (-(dn (E.dist s)) / (n (E.dist s) * scale (E.coord s))) s := by
  refine ((E.phase_deriv _).comp s (E.coord_deriv s)).congr_deriv ?_
  rw [mul_comm, E.kernel_change]
  change -b * dn (E.dist s) / (n (E.dist s) ^ 2 * E.dist s) = _
  field_simp [(E.n_pos (E.dist_gt s).le).ne', (E.dist_pos s).ne', (scale_pos (E.coord s)).ne']
  linear_combination dn (E.dist s) * E.dist_eq s

/-- A component of the position vector in the moving orthonormal frame. -/
def component (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  b * (E.coord s * A s - B s) / n (E.dist s)

private theorem component_algebra {R N L : ℝ} (A B q D : ℝ) (hb : 0 < b)
    (hn : 0 < N) (hl : 0 < L) (hr : R * N = b * L) (hs : L ^ 2 = 1 + q ^ 2) :
    (b * ((N + R * D) / b * A + q * (-D / (N * L) * B) - -(-D / (N * L) * A)) * N -
      b * (q * A - B) * (D * (q / L))) / N ^ 2 = A := by
  field_simp
  linear_combination A * D * L * hr + b * A * D * hs

theorem component_ode {A B : ℝ → ℝ} {s : ℝ}
    (hA : HasDerivAt A (-(dn (E.dist s)) / (n (E.dist s) * scale (E.coord s)) * B s) s)
    (hB : HasDerivAt B (-(-(dn (E.dist s)) / (n (E.dist s) * scale (E.coord s)) * A s)) s) :
    HasDerivAt (E.component A B) (A s) s ∧
    HasDerivAt (fun t => n (E.dist t) * A t) (dn (E.dist s) / E.dist s * E.component A B s) s := by
  have hn := (E.deriv _ (E.dist_gt s).le).comp s (E.dist_deriv s)
  have hp := E.n_pos (E.dist_gt s).le
  have hs := scale_pos (E.coord s)
  constructor
  · refine ((((E.coord_deriv s).mul hA).sub hB).const_mul b |>.div hn hp.ne').congr_deriv ?_
    exact component_algebra (A s) (B s) (E.coord s) (dn (E.dist s)) E.hb hp hs
      (E.dist_eq s) (scale_sq _)
  · refine (hn.mul hA).congr_deriv ?_
    change dn (E.dist s) * (E.coord s / scale (E.coord s)) * A s +
      n (E.dist s) * (-(dn (E.dist s)) / (n (E.dist s) * scale (E.coord s)) * B s) =
      dn (E.dist s) / E.dist s * (b * (E.coord s * A s - B s) / n (E.dist s))
    field_simp [(E.dist_pos s).ne']
    linear_combination dn (E.dist s) * (E.coord s * A s - B s) * E.dist_eq s

def ax (s : ℝ) : ℝ := cos (E.pathPhase s)
def ay (s : ℝ) : ℝ := -sin (E.pathPhase s)
def px : ℝ → ℝ := E.component E.ax E.ay
def py : ℝ → ℝ := E.component E.ay (fun t => -E.ax t)

theorem frame (s : ℝ) : E.ax s ^ 2 + E.ay s ^ 2 = 1 := by
  rw [ax, ay, neg_sq, add_comm, Real.sin_sq_add_cos_sq]

theorem projected_norm (s : ℝ) : E.px s ^ 2 + E.py s ^ 2 = E.dist s ^ 2 := by
  have hn := E.n_pos (E.dist_gt s).le
  have hs : (E.dist s * n (E.dist s)) ^ 2 = b ^ 2 * (1 + E.coord s ^ 2) :=
    E.radial_sq _
  unfold px py component
  field_simp
  linear_combination b ^ 2 * (1 + E.coord s ^ 2) * E.frame s - hs

theorem position_norm (s : ℝ) : √(E.px s ^ 2 + E.py s ^ 2) = E.dist s := by
  rw [E.projected_norm, Real.sqrt_sq (E.dist_pos s).le]

theorem constructed_law : IsFermatSphericalRay n dn E.px E.py E.ax E.ay := by
  intro s
  have h := E.pathPhase_deriv s
  have hx : HasDerivAt E.ax
      (-(dn (E.dist s)) / (n (E.dist s) * scale (E.coord s)) * E.ay s) s := by
    refine h.cos.congr_deriv ?_
    unfold ay
    ring
  have hy : HasDerivAt E.ay
      (-(-(dn (E.dist s)) / (n (E.dist s) * scale (E.coord s)) * E.ax s)) s := by
    refine h.sin.neg.congr_deriv ?_
    unfold ax
    ring
  have h₁ := E.component_ode hx hy
  have h₂ := E.component_ode (A := E.ay) (B := fun t => -E.ax t) (s := s)
    (hy.congr_deriv (by ring)) hx.neg
  dsimp only
  simp_rw [E.position_norm]
  exact ⟨E.dist_pos s, (E.n_pos (E.dist_gt s).le).ne', h₁.1, h₂.1, h₁.2, h₂.2⟩

theorem constructed_impact (s : ℝ) :
    opticalAngularMomentum n E.px E.py E.ax E.ay s = -b := by
  rw [opticalAngularMomentum, E.position_norm, px, py]
  unfold component
  have hn := E.n_pos (E.dist_gt s).le
  field_simp
  linear_combination -b * E.frame s

/-- A complete arclength ray with its turning point at s = 0. -/
def canonical : Ray E where
  x := E.px
  y := E.py
  vx := E.ax
  vy := E.ay
  law := E.constructed_law
  exterior0 := (E.position_norm 0).symm ▸ (E.dist_gt 0).le
  speed0 := E.frame 0
  impact := E.constructed_impact 0

theorem canonical_data :
    E.canonical.x 0 = 0 ∧ E.canonical.y 0 = E.radius 0 ∧
      E.canonical.vx 0 = 1 ∧ E.canonical.vy 0 = 0 := by
  have hb : b / n (E.radius 0) = E.radius 0 := by
    rw [div_eq_iff (E.n_pos (E.radius_gt 0).le).ne']
    exact E.turn_eq.symm
  change E.px 0 = 0 ∧ E.py 0 = E.radius 0 ∧ E.ax 0 = 1 ∧ E.ay 0 = 0
  simp [px, py, component, ax, ay, pathPhase, dist, hb]

end Outer
end SeedCore.V5.B5Bend
end

/-!
# Uniqueness by the arclength quadrature

The monotone coordinate removes the turning-point ambiguity. Equality of
the positions and tangent vectors at one time implies equality everywhere.
-/

noncomputable section

namespace SeedCore.V5.B5Bend

open Real Filter MeasureTheory Topology

namespace Ray

variable {n dn : ℝ → ℝ} {b : ℝ} {E : Outer n dn b} (P : Ray E)

theorem travel_offset (s : ℝ) : E.travel (P.q s) - s = E.travel (P.q 0) := by
  let f := fun t => E.travel (P.q t) - t
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    refine (((E.travel_deriv _).comp t (P.q_deriv t)).sub (hasDerivAt_id t)).congr_deriv ?_
    rw [P.radius_q, div_mul_div_cancel₀ (E.slope_pos (P.outside t).le).ne',
      div_self E.hb.ne', sub_self]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simpa only [f, sub_zero] using h

theorem position_formula (s : ℝ) :
    P.x s = b * (P.q s * P.vx s - P.vy s) / n (P.r s) ∧
    P.y s = b * (P.q s * P.vy s + P.vx s) / n (P.r s) := by
  have hn := E.n_pos (P.outside s).le
  have hq : b * P.q s = n (P.r s) * (P.x s * P.vx s + P.y s * P.vy s) :=
    mul_div_cancel₀ _ E.hb.ne'
  constructor
  · rw [eq_div_iff hn.ne']
    linear_combination -P.vx s * hq + P.vy s * P.cross s - P.x s * n (P.r s) * P.unit s
  · rw [eq_div_iff hn.ne']
    linear_combination -P.vy s * hq - P.vx s * P.cross s - P.y s * n (P.r s) * P.unit s

theorem same_q {Q : Ray E} (h : P.q 0 = Q.q 0) : P.q = Q.q := by
  funext s
  apply E.travel_bij.1.injective
  have hp := P.travel_offset s
  rw [h] at hp
  linarith [Q.travel_offset s]

theorem same_velocity {Q : Ray E} (h : P.q 0 = Q.q 0)
    (hx : P.vx 0 = Q.vx 0) (hy : P.vy 0 = Q.vy 0) :
    P.vx = Q.vx ∧ P.vy = Q.vy := by
  have he (s : ℝ) : P.rate s = Q.rate s := by
    rw [P.rate_eq, Q.rate_eq, ← P.radius_q, ← Q.radius_q, P.same_q h]
  let f := fun s => (P.vx s - Q.vx s) ^ 2 + (P.vy s - Q.vy s) ^ 2
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨hx₁, hy₁⟩ := P.velocity_deriv s
    obtain ⟨hx₂, hy₂⟩ := Q.velocity_deriv s
    refine (((hx₁.sub hx₂).pow 2).add ((hy₁.sub hy₂).pow 2)).congr_deriv ?_
    rw [he]
    norm_num
    ring
  have hfg (s : ℝ) : f s = 0 := by
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s 0
    rw [hc]
    simp [f, hx, hy]
  have hz (s : ℝ) : P.vx s = Q.vx s ∧ P.vy s = Q.vy s := by
    have hc := hfg s
    unfold f at hc
    constructor <;> nlinarith [sq_nonneg (P.vx s - Q.vx s), sq_nonneg (P.vy s - Q.vy s)]
  exact ⟨funext fun s => (hz s).1, funext fun s => (hz s).2⟩

theorem eq_of_data {Q : Ray E} (hx : P.x 0 = Q.x 0) (hy : P.y 0 = Q.y 0)
    (hu : P.vx 0 = Q.vx 0) (hv : P.vy 0 = Q.vy 0) : P = Q := by
  have h : P.q 0 = Q.q 0 := by simp only [q, r, proj, hx, hy, hu, hv]
  obtain ⟨h₁, h₂⟩ := P.same_velocity h hu hv
  have hq := P.same_q h
  have h₃ : P.x = Q.x := by
    funext s
    rw [(P.position_formula s).1, (Q.position_formula s).1, ← P.radius_q, ← Q.radius_q,
      hq, h₁, h₂]
  have h₄ : P.y = Q.y := by
    funext s
    rw [(P.position_formula s).2, (Q.position_formula s).2, ← P.radius_q, ← Q.radius_q,
      hq, h₁, h₂]
  cases P
  cases Q
  congr

end Ray

namespace Outer

variable {n dn : ℝ → ℝ} {b : ℝ} (E : Outer n dn b)

theorem unique_complete :
    ∃! P : Ray E, P.x 0 = 0 ∧ P.y 0 = E.radius 0 ∧ P.vx 0 = 1 ∧ P.vy 0 = 0 := by
  refine ⟨E.canonical, E.canonical_data, ?_⟩
  rintro P ⟨hx, hy, hu, hv⟩
  obtain ⟨hx', hy', hu', hv'⟩ := E.canonical_data
  exact P.eq_of_data (hx.trans hx'.symm) (hy.trans hy'.symm) (hu.trans hu'.symm)
    (hv.trans hv'.symm)

end Outer
end SeedCore.V5.B5Bend
end

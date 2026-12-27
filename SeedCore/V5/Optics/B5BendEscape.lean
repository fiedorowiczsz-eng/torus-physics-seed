import SeedCore.V5.Optics.B5BendTrap
import SeedCore.V5.Optics.B5BendExistence
import Mathlib.Analysis.ODE.Gronwall

/-!
# Physical scattering criterion

Two-ended escape is expressed purely by the spatial radius on an
arclength solution. Integrability of the curvature is a conclusion after
the outer branch has been found.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

structure FermatArc (n dn : ℝ → ℝ) (b : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  vx : ℝ → ℝ
  vy : ℝ → ℝ
  law : IsFermatSphericalRay n dn x y vx vy
  unit : ∀ s, vx s ^ 2 + vy s ^ 2 = 1
  impact : opticalAngularMomentum n x y vx vy 0 = -b

namespace FermatArc

variable {n dn : ℝ → ℝ} {b : ℝ} (P : FermatArc n dn b)

def r (t : ℝ) : ℝ := √(P.x t ^ 2 + P.y t ^ 2)
def speed (t : ℝ) : ℝ := (P.x t * P.vx t + P.y t * P.vy t) / P.r t

theorem r_deriv (s : ℝ) : HasDerivAt P.r (P.speed s) s := by
  obtain ⟨hr, _, hx, hy, _, _⟩ := P.law s
  refine (((hx.pow 2).add (hy.pow 2)).sqrt (Real.sqrt_pos.mp hr).ne').congr_deriv ?_
  unfold speed r
  norm_num
  ring

theorem radial_identity (s : ℝ) :
    P.speed s ^ 2 * opticalRadius n (P.r s) ^ 2 = opticalRadius n (P.r s) ^ 2 - b ^ 2 := by
  have hp : 0 < P.r s := (P.law s).1
  have hsq : P.r s ^ 2 = P.x s ^ 2 + P.y s ^ 2 := Real.sq_sqrt (by positivity)
  have hc : n (P.r s) * (P.x s * P.vy s - P.y s * P.vx s) = -b :=
    (fermat_bouguer_conserved P.law s 0).trans P.impact
  have hd : (n (P.r s) * (P.x s * P.vy s - P.y s * P.vx s)) ^ 2 = b ^ 2 := by
    rw [hc, neg_sq]
  unfold speed opticalRadius
  rw [← hd, div_pow, mul_pow (P.r s), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne'), hsq]
  linear_combination n (P.r s) ^ 2 * (P.x s ^ 2 + P.y s ^ 2) * P.unit s

end FermatArc

structure Escape (n dn : ℝ → ℝ) (wall b : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  vx : ℝ → ℝ
  vy : ℝ → ℝ
  law : IsFermatSphericalRay n dn x y vx vy
  exterior : ∀ s, wall < √(x s ^ 2 + y s ^ 2)
  unit : ∀ s, vx s ^ 2 + vy s ^ 2 = 1
  impact : opticalAngularMomentum n x y vx vy 0 = -b
  incoming : Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atBot atTop
  outgoing : Tendsto (fun s => √(x s ^ 2 + y s ^ 2)) atTop atTop

namespace Escape

variable {n dn : ℝ → ℝ} {wall b : ℝ} (P : Escape n dn wall b)

def arc : FermatArc n dn b := ⟨P.x, P.y, P.vx, P.vy, P.law, P.unit, P.impact⟩

def r (t : ℝ) : ℝ := √(P.x t ^ 2 + P.y t ^ 2)
def speed (t : ℝ) : ℝ := (P.x t * P.vx t + P.y t * P.vy t) / P.r t

theorem r_deriv (s : ℝ) : HasDerivAt P.r (P.speed s) s := P.arc.r_deriv s

theorem radial_identity (s : ℝ) :
    P.speed s ^ 2 * opticalRadius n (P.r s) ^ 2 = opticalRadius n (P.r s) ^ 2 - b ^ 2 :=
  P.arc.radial_identity s

theorem reaches_barrier : ∃ t, opticalRadius n (P.r t) ^ 2 = b ^ 2 :=
  Trap.escape_forces_turn P.law P.unit P.impact P.incoming P.outgoing

theorem outside_cut (E : Outer n dn b) : E.cut ≤ P.r 0 := by
  by_contra! h
  have hc : Continuous P.r := continuous_iff_continuousAt.mpr fun t => (P.r_deriv t).continuousAt
  have ht : Tendsto P.r atTop atTop := P.outgoing
  obtain ⟨T, hT⟩ := (ht.eventually (eventually_ge_atTop E.cut)).exists
  obtain ⟨t, hrt⟩ := intermediate_value_univ 0 T hc (show E.cut ∈ Icc (P.r 0) (P.r T)
    from ⟨h.le, hT⟩)
  have hh := P.radial_identity t
  rw [hrt] at hh
  have hp : 0 < opticalRadius n E.cut := mul_pos E.hcut (E.n_pos le_rfl)
  have hg := pow_lt_pow_left₀ E.edge hp.le (by decide : 2 ≠ 0)
  nlinarith [mul_nonneg (sq_nonneg (P.speed t)) (sq_nonneg (opticalRadius n E.cut))]

def toRay (E : Outer n dn b) : Ray E where
  x := P.x
  y := P.y
  vx := P.vx
  vy := P.vy
  law := P.law
  speed0 := P.unit 0
  impact := P.impact
  exterior0 := P.outside_cut E

include P in
/-- At a double root the radial displacement cannot leave zero in finite
arclength. The derivative estimate is checked below for each physical index. -/
theorem critical_stop {Z dZ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hd : ∀ r, wall < r → HasDerivAt Z (dZ r) r)
    (hroot : ∀ r, wall < r → opticalRadius n r ^ 2 = b ^ 2 → Z r = 0)
    (hfar : ∀ᶠ r in atTop, Z r ≠ 0)
    (hbound : ∀ r, wall < r →
      m ^ 2 * (dZ r) ^ 2 * (opticalRadius n r ^ 2 - b ^ 2) ≤ Z r ^ 2 * opticalRadius n r ^ 2) :
    False := by
  let f := fun t => Z (P.r t)
  let df := fun t => dZ (P.r t) * P.speed t
  have hf (s : ℝ) : HasDerivAt f (df s) s := (hd _ (P.exterior s)).comp s (P.r_deriv s)
  have hb (s : ℝ) : ‖df s‖ ≤ (1 / m) * ‖f s‖ := by
    have hr : 0 < P.r s := (P.law s).1
    have hn : n (P.r s) ≠ 0 := (P.law s).2.1
    have hp : 0 < opticalRadius n (P.r s) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hr.ne' hn)
    have hs : (m * df s) ^ 2 ≤ f s ^ 2 := by
      apply le_of_mul_le_mul_right _ hp
      dsimp only [f, df]
      rw [mul_pow, mul_pow, ← mul_assoc, mul_assoc (m ^ 2 * dZ (P.r s) ^ 2),
        P.radial_identity]
      exact hbound _ (P.exterior s)
    have he := sq_le_sq.mp hs
    rw [abs_mul, abs_of_pos hm] at he
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_div, ← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
    exact he
  obtain ⟨s, hs⟩ := P.reaches_barrier
  have hz : f s = 0 := hroot _ (P.exterior s) hs
  have ht : Tendsto P.r atTop atTop := P.outgoing
  obtain ⟨T, hT, hne⟩ := ((eventually_ge_atTop s).and (ht.eventually hfar)).exists
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  exact hne (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hc.continuousOn (fun t _ => (hf t).hasDerivWithinAt) hz
    (fun t _ => hb t) T ⟨hT, le_rfl⟩)

end Escape

namespace Outer

variable {n dn : ℝ → ℝ} {wall b : ℝ} (E : Outer n dn b)

theorem scattering_exists (hw : wall ≤ E.cut) : Nonempty (Escape n dn wall b) :=
  ⟨⟨E.canonical.x, E.canonical.y, E.canonical.vx, E.canonical.vy, E.canonical.law,
    fun s => hw.trans_lt (E.canonical.outside s), E.canonical.unit, E.canonical.impact,
    E.canonical.escapes.1, E.canonical.escapes.2⟩⟩

end Outer

/-- A strictly supercritical impact has an inner cutoff to the right of contact. -/
theorem exterior_cut {n : ℝ → ℝ} {b p : ℝ} (hb : 0 < b)
    (h : opticalRadius n p ^ 2 < b ^ 2) (hc : ContinuousAt n p) :
    ∃ c, p < c ∧ opticalRadius n c < b := by
  have he : opticalRadius n p < b := by nlinarith
  have hR : ContinuousAt (opticalRadius n) p := continuousAt_id.mul hc
  have hh : ∀ᶠ r in 𝓝[>] p, opticalRadius n r < b :=
    (hR.eventually (eventually_lt_nhds he)).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ r in 𝓝[>] p, p < r := self_mem_nhdsWithin
  exact (hi.and hh).exists

end SeedCore.V5.B5Bend

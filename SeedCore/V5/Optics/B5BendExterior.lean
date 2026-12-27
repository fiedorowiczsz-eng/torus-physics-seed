import SeedCore.V5.Optics.B5BendOrientation
import SeedCore.V5.Optics.B5BendIncident

/-!
# Exterior initial data at a simple turn

The ray is specified at a single point on the accessible component,
without conditions at the two ends of the trajectory. The impact is
the conserved optical angular momentum, with the clockwise convention.
We solve the complete initial-value problem even when q is not monotone.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Bend

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

namespace Escape

variable {n dn : ℝ → ℝ} {wall b : ℝ} (P : Escape n dn wall b) (F : SimpleTurn n dn b)

include F in
theorem eq_of_data {Q : Escape n dn wall b} (hx : P.x 0 = Q.x 0) (hy : P.y 0 = Q.y 0)
    (hu : P.vx 0 = Q.vx 0) (hv : P.vy 0 = Q.vy 0) : P = Q := by
  have hh : P.signed F 0 = Q.signed F 0 := by
    simp only [signed, FermatArc.signed, FermatArc.q, FermatArc.r, arc, hx, hy, hu, hv]
  obtain ⟨T, U, V, ht, _, hx₁, hy₁, hu₁, hv₁⟩ := P.rigid F
  obtain ⟨T', U', V', ht', _, hx₂, hy₂, hu₂, hv₂⟩ := Q.rigid F
  have ht₀ : T' = T := by rw [ht, ht', hh]
  clear ht ht'
  subst T'
  have h₁ := (hu₁ 0).symm.trans (hu.trans (hu₂ 0))
  have h₂ := (hv₁ 0).symm.trans (hv.trans (hv₂ 0))
  rw [zero_add] at h₁ h₂
  have he : U' = U := by
    linear_combination -F.vx T * h₁ - F.vy T * h₂ - (U' - U) * F.unit T
  have he' : V' = V := by
    linear_combination F.vy T * h₁ - F.vx T * h₂ - (V' - V) * F.unit T
  subst U'
  subst V'
  have h₃ : P.x = Q.x := (funext hx₁).trans (funext hx₂).symm
  have h₄ : P.y = Q.y := (funext hy₁).trans (funext hy₂).symm
  have h₅ : P.vx = Q.vx := (funext hu₁).trans (funext hu₂).symm
  have h₆ : P.vy = Q.vy := (funext hv₁).trans (funext hv₂).symm
  cases P
  cases Q
  congr

end Escape

namespace FermatArc

variable {n dn : ℝ → ℝ} {b : ℝ} (P : FermatArc n dn b) (F : SimpleTurn n dn b)

theorem eq_of_data {Q : FermatArc n dn b} (h₀ : F.a ≤ P.r 0)
    (hx : P.x 0 = Q.x 0) (hy : P.y 0 = Q.y 0)
    (hu : P.vx 0 = Q.vx 0) (hv : P.vy 0 = Q.vy 0) : P = Q := by
  have h₁ : F.a ≤ Q.r 0 := by rw [r, ← hx, ← hy]; exact h₀
  exact congrArg Escape.arc ((P.toEscape F F.ha h₀).eq_of_data F
    (Q := Q.toEscape F F.ha h₁) hx hy hu hv)

theorem cross (s : ℝ) : n (P.r s) * (P.x s * P.vy s - P.y s * P.vx s) = -b :=
  (fermat_bouguer_conserved P.law s 0).trans P.impact

theorem position_formula (hb : 0 < b) (s : ℝ) :
    P.x s = b * (P.q s * P.vx s - P.vy s) / n (P.r s) ∧
    P.y s = b * (P.q s * P.vy s + P.vx s) / n (P.r s) := by
  have hn : n (P.r s) ≠ 0 := (P.law s).2.1
  have hq : b * P.q s = n (P.r s) * (P.x s * P.vx s + P.y s * P.vy s) := by
    rw [q, mul_div_cancel₀ _ hb.ne']
    ring
  constructor
  · rw [eq_div_iff hn]
    linear_combination -P.vx s * hq + P.vy s * P.cross s - P.x s * n (P.r s) * P.unit s
  · rw [eq_div_iff hn]
    linear_combination -P.vy s * hq - P.vx s * P.cross s - P.y s * n (P.r s) * P.unit s

private theorem component_shift {f g : ℝ → ℝ} {t s df dg : ℝ}
    (a c : ℝ) (hf : HasDerivAt f df (s + t)) (hg : HasDerivAt g dg (s + t)) :
    HasDerivAt (fun z => a * f (z + t) + c * g (z + t)) (a * df + c * dg) s := by
  refine (((hf.const_mul a).add (hg.const_mul c)).comp s
    ((hasDerivAt_id s).add_const t)).congr_deriv ?_
  rw [mul_one]

private theorem rotated_norm (x y : ℝ) {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    (a * x + -c * y) ^ 2 + (c * x + a * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * h

def move (t : ℝ) {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) : FermatArc n dn b where
  x := fun s => a * P.x (s + t) + -c * P.y (s + t)
  y := fun s => c * P.x (s + t) + a * P.y (s + t)
  vx := fun s => a * P.vx (s + t) + -c * P.vy (s + t)
  vy := fun s => c * P.vx (s + t) + a * P.vy (s + t)
  law := by
    intro s
    obtain ⟨hr, hn, hx, hy, hpx, hpy⟩ := P.law (s + t)
    dsimp only
    simp_rw [rotated_norm _ _ h]
    refine ⟨hr, hn, component_shift a (-c) hx hy, component_shift c a hx hy, ?_, ?_⟩
    · have he (z : ℝ) : n (√(P.x (z + t) ^ 2 + P.y (z + t) ^ 2)) *
          (a * P.vx (z + t) + -c * P.vy (z + t)) =
        a * (n (P.r (z + t)) * P.vx (z + t)) + -c * (n (P.r (z + t)) * P.vy (z + t)) := by
        unfold r
        ring
      simp_rw [he]
      refine (component_shift a (-c) hpx hpy).congr_deriv ?_
      ring
    · have he (z : ℝ) : n (√(P.x (z + t) ^ 2 + P.y (z + t) ^ 2)) *
          (c * P.vx (z + t) + a * P.vy (z + t)) =
        c * (n (P.r (z + t)) * P.vx (z + t)) + a * (n (P.r (z + t)) * P.vy (z + t)) := by
        unfold r
        ring
      simp_rw [he]
      refine (component_shift c a hpx hpy).congr_deriv ?_
      ring
  unit := fun s => by rw [rotated_norm _ _ h, P.unit]
  impact := by
    rw [opticalAngularMomentum, rotated_norm _ _ h, zero_add]
    change n (P.r t) * _ = -b
    linear_combination n (P.r t) * (P.x t * P.vy t - P.y t * P.vx t) * h + P.cross t


theorem move_prescribed (t u v : ℝ) (hu : u ^ 2 + v ^ 2 = 1) :
    ∃ Q : FermatArc n dn b, Q.r 0 = P.r t ∧ Q.q 0 = P.q t ∧ Q.vx 0 = u ∧ Q.vy 0 = v := by
  let a := u * P.vx t + v * P.vy t
  let c := v * P.vx t - u * P.vy t
  have h : a ^ 2 + c ^ 2 = 1 := by
    unfold a c
    linear_combination (u ^ 2 + v ^ 2) * P.unit t + hu
  have hr : (P.move t h).r 0 = P.r t := by simp only [r, move, zero_add, rotated_norm _ _ h]
  refine ⟨P.move t h, hr, ?_, ?_, ?_⟩
  · rw [q, q, hr]
    simp only [move, zero_add]
    apply congrArg (· / b)
    linear_combination n (P.r t) * (P.x t * P.vx t + P.y t * P.vy t) * h
  · simp only [move, zero_add, a, c]
    linear_combination u * P.unit t
  · simp only [move, zero_add, a, c]
    linear_combination v * P.unit t

end FermatArc

namespace SimpleTurn

variable {n dn : ℝ → ℝ} {b : ℝ} (F : SimpleTurn n dn b)

def arc : FermatArc n dn b := (F.solution F.ha).arc

theorem arc_radius : F.arc.r = F.r := funext F.position

theorem arc_q (t : ℝ) : F.arc.q t = F.q t := by
  have hs : F.arc.speed t = b * F.q t / opticalRadius n (F.r t) := by
    have h := F.arc.r_deriv t
    rw [F.arc_radius] at h
    exact h.unique (F.r_deriv t)
  apply mul_left_cancel₀ F.hb.ne'
  rw [F.arc.q_eq F.hb, hs, F.arc_radius, div_mul_cancel₀ _ (F.opt_pos (F.r_ge t)).ne']

theorem prescribed_radius {r q : ℝ} (hr : F.a ≤ r)
    (hq : (b * q) ^ 2 = opticalRadius n r ^ 2 - b ^ 2) :
    ∃ t, F.arc.r t = r ∧ F.arc.q t = q := by
  let w := b * q / F.factor r
  have hp := F.factor_pos hr
  have hh : w ^ 2 = r - F.a := by
    unfold w
    rw [div_pow, hq, ← F.factor_identity hr,
      mul_div_cancel_right₀ _ (sq_pos_of_pos hp).ne']
  have he : F.r (F.clock w) = r := by
    rw [SimpleTurn.r, F.coord_clock, R, hh]
    ring
  refine ⟨F.clock w, by rw [F.arc_radius, he], ?_⟩
  rw [F.arc_q, SimpleTurn.q, F.coord_clock, he, show w = b * q / F.factor r from rfl,
    div_mul_cancel₀ _ hp.ne', mul_div_cancel_left₀ _ F.hb.ne']

/-- Existence and uniqueness among all complete unit-speed solutions of the
component momentum law. The field inside the root can be arbitrary. -/
theorem exterior_ivp {x y u v : ℝ} (hr : F.a ≤ √(x ^ 2 + y ^ 2))
    (hu : u ^ 2 + v ^ 2 = 1) (hm : n (√(x ^ 2 + y ^ 2)) * (x * v - y * u) = -b) :
    ∃! P : FermatArc n dn b, P.x 0 = x ∧ P.y 0 = y ∧ P.vx 0 = u ∧ P.vy 0 = v := by
  let r := √(x ^ 2 + y ^ 2)
  let q := n r * (x * u + y * v) / b
  change n r * (x * v - y * u) = -b at hm
  have hn : 0 < n r := F.index_pos hr
  have hq : b * q = n r * (x * u + y * v) := mul_div_cancel₀ _ F.hb.ne'
  have hr₂ : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hc : (n r * (x * v - y * u)) ^ 2 = b ^ 2 := by rw [hm, neg_sq]
  have ho : (b * q) ^ 2 = opticalRadius n r ^ 2 - b ^ 2 := by
    rw [hq, ← hc, opticalRadius, mul_pow r, hr₂]
    linear_combination (x ^ 2 + y ^ 2) * n r ^ 2 * hu
  obtain ⟨t, ht, hq'⟩ := F.prescribed_radius hr ho
  obtain ⟨P, hR, hP, hU, hV⟩ := F.arc.move_prescribed t u v hu
  rw [ht] at hR
  rw [hq'] at hP
  have hx : P.x 0 = x := by
    rw [(P.position_formula F.hb _).1, hP, hU, hV, hR, div_eq_iff hn.ne']
    linear_combination u * hq - v * hm + x * n r * hu
  have hy : P.y 0 = y := by
    rw [(P.position_formula F.hb _).2, hP, hU, hV, hR, div_eq_iff hn.ne']
    linear_combination v * hq + u * hm + y * n r * hu
  refine ⟨P, ⟨hx, hy, hU, hV⟩, ?_⟩
  rintro Q ⟨hx', hy', hU', hV'⟩
  exact Q.eq_of_data F (by rw [FermatArc.r, hx', hy']; exact hr)
    (hx'.trans hx.symm) (hy'.trans hy.symm) (hU'.trans hU.symm) (hV'.trans hV.symm)

end SimpleTurn

namespace FermatArc

variable {n dn : ℝ → ℝ} {b : ℝ} (P : FermatArc n dn b) (F : SimpleTurn n dn b)
variable (h₀ : F.a ≤ P.r 0)

include h₀

theorem signed_mono : StrictMono (P.signed F) := by
  intro u v huv
  apply F.clock_ranges.1.lt_iff_lt.mp
  rw [P.clock_offset F h₀ u, P.clock_offset F h₀ v]
  exact add_lt_add_left huv _

theorem radial_speed (s : ℝ) :
    deriv P.r s = b * P.q s / opticalRadius n (P.r s) := by
  rw [(P.r_deriv s).deriv, P.q_eq F.hb,
    mul_div_cancel_right₀ _ (F.opt_pos (P.outside_turn F h₀ s)).ne']

theorem signed_speed (s : ℝ) :
    deriv P.r s = P.signed F s * F.factor (P.r s) / opticalRadius n (P.r s) := by
  rw [P.radial_speed F h₀, signed, div_mul_cancel₀ _ (F.factor_pos (P.outside_turn F h₀ s)).ne']

theorem turn :
    ∃ t, P.r t = F.a ∧ deriv P.r t = 0 ∧ deriv (deriv P.r) t = slope n dn F.a / b ∧
      0 < deriv (deriv P.r) t ∧ (∀ s, s ≠ t → P.r t < P.r s) ∧
      (∀ s, s < t → deriv P.r s < 0) ∧ (∀ s, t < s → 0 < deriv P.r s) := by
  let t := -F.clock (P.signed F 0)
  have hw : P.signed F t = 0 := by
    apply F.clock_ranges.1.injective
    rw [P.clock_offset F h₀, show F.clock 0 = 0 by simp [SimpleTurn.clock]]
    exact neg_add_cancel _
  have hr : P.r t = F.a := by rw [← P.signed_radius F h₀, hw, F.R_zero]
  have hq : P.q t = 0 := by
    have hh := P.q_square F.hb t
    rw [hr, F.contact, sub_self, sq_eq_zero_iff, mul_eq_zero] at hh
    exact hh.resolve_left F.hb.ne'
  have ha : deriv (deriv P.r) t = slope n dn F.a / b := by
    have hd := (F.opt_deriv (P.outside_turn F h₀ t)).comp t (P.r_deriv t)
    have he := ((P.q_deriv t).const_mul b).div hd (F.opt_pos (P.outside_turn F h₀ t)).ne'
    rw [funext (P.radial_speed F h₀)]
    refine (he.congr_deriv ?_).deriv
    rw [Function.comp_apply, hr, F.contact, hq, mul_zero, zero_mul, sub_zero]
    field_simp [F.hb.ne']
  have hm := P.signed_mono F h₀
  refine ⟨t, hr, by rw [P.radial_speed F h₀, hq, mul_zero, zero_div], ha,
    ha.symm ▸ div_pos F.simple F.hb, ?_, ?_, ?_⟩
  · intro s hs
    rw [hr, ← P.signed_radius F h₀ s]
    exact F.R_gt (fun h => hs (hm.injective (h.trans hw.symm)))
  · intro s hs
    have hp := P.outside_turn F h₀ s
    rw [P.signed_speed F h₀]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ((hm hs).trans_eq hw) (F.factor_pos hp))
      (F.opt_pos hp)
  · intro s hs
    have hp := P.outside_turn F h₀ s
    rw [P.signed_speed F h₀]
    exact div_pos (mul_pos (hw ▸ hm hs : 0 < P.signed F s) (F.factor_pos hp)) (F.opt_pos hp)

/-- The only trajectory hypothesis beyond the arclength equations and
angular momentum is that the initial point is on the outer component. -/
theorem scattering {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (hu : Tendsto u l atBot) (hv : Tendsto v l atTop) :
    Tendsto P.r atBot atTop ∧ Tendsto P.r atTop atTop ∧
    IntegrableOn (polarDensity n b) (Ioi F.a) ∧
    Tendsto (fun i => ∫ s in u i..v i, curvature P.x P.y s) l
      (𝓝 (2 * (∫ r in Ioi F.a, polarDensity n b r) - π)) := by
  let Q := P.toEscape F F.ha h₀
  have he : curvature P.x P.y = Q.rate := by
    have hx : deriv P.x = P.vx := funext fun s => (P.law s).2.2.1.deriv
    have hy : deriv P.y = P.vy := funext fun s => (P.law s).2.2.2.1.deriv
    funext s
    rw [curvature, hx, hy]
    rfl
  rw [he]
  exact ⟨Q.incoming, Q.outgoing, F.radial_integrable, Q.scattering_limit F hu hv⟩

end FermatArc
end SeedCore.V5.B5Bend

namespace SeedCore.V5.B5Bend.Medium

open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay

variable {n dn : ℝ → ℝ} {wall b : ℝ} (H : Medium n dn wall) (F : SimpleTurn n dn b)
variable {x y u v : ℝ → ℝ}

theorem inner_barrier (hw : wall < F.a) :
    ∃ c : ℝ, wall < c ∧ c < F.a ∧ opticalRadius n c < b := by
  have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp (F.opt_deriv le_rfl)).1
  rw [slope_fun_def_field] at hd
  have h₁ : ∀ᶠ c in 𝓝[<] F.a, wall < c := (eventually_gt_nhds hw).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ c in 𝓝[<] F.a, c < F.a := self_mem_nhdsWithin
  obtain ⟨c, hc, h, hh⟩ := (h₁.and (h₂.and (hd.eventually (eventually_gt_nhds F.simple)))).exists
  have he := (lt_div_iff_of_neg (sub_neg.mpr h)).mp hh
  rw [F.contact] at he
  exact ⟨c, hc, h, by linarith⟩

include H

/-- Arclength normalization propagates from one point. No behavior of the
equations below the inner optical barrier is used. -/
theorem speed_from_initial (hw : wall < F.a) (hl : IsFermatSphericalRay n dn x y u v)
    (hr : F.a ≤ √(x 0 ^ 2 + y 0 ^ 2)) (hu : u 0 ^ 2 + v 0 ^ 2 = 1)
    (hm : opticalAngularMomentum n x y u v 0 = -b) (s : ℝ) :
    u s ^ 2 + v s ^ 2 = 1 := by
  obtain ⟨c, hc, hca, hedge⟩ := inner_barrier F hw
  let r := fun t => √(x t ^ 2 + y t ^ 2)
  let e := fun t => (n (r t) * u t) ^ 2 + (n (r t) * v t) ^ 2 - n (r t) ^ 2
  have hd (t : ℝ) : HasDerivAt r ((x t * u t + y t * v t) / r t) t := by
    obtain ⟨hp, _, hx, hy, _, _⟩ := hl t
    refine (((hx.pow 2).add (hy.pow 2)).sqrt (Real.sqrt_pos.mp hp).ne').congr_deriv ?_
    unfold r
    norm_num
    ring
  have hcont : Continuous r := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he (t : ℝ) (ht : c ≤ r t) : HasDerivAt e 0 t := by
    obtain ⟨_, _, _, _, hpx, hpy⟩ := hl t
    have hn := (H.smooth _ (hc.trans_le ht)).comp t (hd t)
    refine (((hpx.pow 2).add (hpy.pow 2)).sub (hn.pow 2)).congr_deriv ?_
    unfold r
    norm_num [Function.comp_def]
    ring
  have hs (t : ℝ) : e t = 0 ↔ u t ^ 2 + v t ^ 2 = 1 := by
    have hn : n (r t) ≠ 0 := (hl t).2.1
    rw [show e t = n (r t) ^ 2 * (u t ^ 2 + v t ^ 2 - 1) by unfold e; ring,
      mul_eq_zero, or_iff_right (pow_ne_zero 2 hn), sub_eq_zero]
  have hbar (t : ℝ) (ht : c ≤ r t) (hz : e t = 0) : c < r t := by
    refine lt_of_le_of_ne ht fun h => ?_
    have hlm : n (r t) * (x t * v t - y t * u t) = -b :=
      (fermat_bouguer_conserved hl t 0).trans hm
    have hsq : r t ^ 2 = x t ^ 2 + y t ^ 2 := Real.sq_sqrt (by positivity)
    have hdet : opticalRadius n (r t) ^ 2 = b ^ 2 + (n (r t) * (x t * u t + y t * v t)) ^ 2 := by
      have h₂ : (n (r t) * (x t * v t - y t * u t)) ^ 2 = b ^ 2 := by rw [hlm, neg_sq]
      rw [← h₂, opticalRadius, mul_pow (r t), hsq]
      linear_combination -(x t ^ 2 + y t ^ 2) * n (r t) ^ 2 * (hs t).mp hz
    rw [← h] at hdet
    exact (pow_lt_pow_left₀ hedge (H.opt_pos hc).le (by decide : 2 ≠ 0)).not_ge
      (hdet.symm ▸ le_add_of_nonneg_right (sq_nonneg _))
  let S := {t | c ≤ r t}
  let U := {t | c < r t}
  have hS : IsClosed S := isClosed_le continuous_const hcont
  have hU : IsOpen U := isOpen_lt continuous_const hcont
  have hclosed : IsClosed (S ∩ e ⁻¹' {0}) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      (fun t ht => (he t ht).continuousAt.continuousWithinAt) hS isClosed_singleton
  have hopen : IsOpen (U ∩ e ⁻¹' {0}) :=
    hU.isOpen_inter_preimage_of_deriv_eq_zero
      (fun t ht => (he t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (he t (le_of_lt ht)).deriv) {0}
  have heq : S ∩ e ⁻¹' {0} = U ∩ e ⁻¹' {0} :=
    Set.ext fun t => ⟨fun h => ⟨hbar t h.1 h.2, h.2⟩, fun h => ⟨(show c < r t from h.1).le, h.2⟩⟩
  rw [← heq] at hopen
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hca.le.trans hr, (hs 0).mpr hu⟩
  exact (hs s).mp (show s ∈ S ∩ e ⁻¹' {0} by rw [hall]; trivial).2

/-- End-to-end improper scattering from initial data on a possibly
nonmonotone exterior. Both limits allow independent cutoffs. -/
theorem from_initial (hw : wall < F.a) (hl : IsFermatSphericalRay n dn x y u v)
    (hr : F.a ≤ √(x 0 ^ 2 + y 0 ^ 2)) (hu : u 0 ^ 2 + v 0 ^ 2 = 1)
    (hm : opticalAngularMomentum n x y u v 0 = -b)
    {ι : Type*} {l : Filter ι} {p q c z : ι → ℝ}
    (hp : Tendsto p l atBot) (hq : Tendsto q l atTop)
    (hc : Tendsto c l (𝓝[>] F.a)) (hz : Tendsto z l atTop) :
    let r := fun s => √(x s ^ 2 + y s ^ 2)
    let δ := 2 * (∫ R in Ioi F.a, polarDensity n b R) - π
    (∀ s, u s ^ 2 + v s ^ 2 = 1) ∧ Tendsto r atBot atTop ∧ Tendsto r atTop atTop ∧
    (∃ t, r t = F.a ∧ deriv r t = 0 ∧ deriv (deriv r) t = slope n dn F.a / b ∧
      0 < deriv (deriv r) t ∧ (∀ s, s ≠ t → r t < r s) ∧
      (∀ s, s < t → deriv r s < 0) ∧ (∀ s, t < s → 0 < deriv r s)) ∧
    IntegrableOn (polarDensity n b) (Ioi F.a) ∧
    Tendsto (fun i => ∫ s in p i..q i, curvature x y s) l (𝓝 δ) ∧
    Tendsto (fun i => 2 * (∫ R in c i..z i, polarDensity n b R) - π) l (𝓝 δ) := by
  intro r δ
  let P : FermatArc n dn b := ⟨x, y, u, v, hl, H.speed_from_initial F hw hl hr hu hm, hm⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := P.scattering F hr hp hq
  exact ⟨P.unit, h₁, h₂, P.turn F hr, h₃, h₄, ((F.improper_limit hc hz).const_mul 2).sub_const π⟩

end SeedCore.V5.B5Bend.Medium

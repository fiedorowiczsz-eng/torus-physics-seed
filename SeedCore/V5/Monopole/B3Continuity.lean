import SeedCore.V5.Monopole.B3IntManifold
import SeedCore.V5.Monopole.B3IntRadius
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
Topological stability of the Kronecker integral. Only interpolations
between two nearby angular maps need to be differentiated. The original
homotopy below need not have derivatives at any point.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B3Continuous

open SeedCore.V5.B3Int Filter Topology Real
open scoped Manifold ContDiff


theorem density_family (F : ℝ × Plane → Space) (h : ContDiff ℝ 2 F) :
    Continuous (fun q : ℝ × Plane => density (fun p => F (q.1,p)) q.2) := by
  let a : ℝ × Plane := (0,1,0)
  let b : ℝ × Plane := (0,0,1)
  have he (q : ℝ × Plane) : density (fun p => F (q.1,p)) q.2 =
      det3 (F q) (fderiv ℝ F q a) (fderiv ℝ F q b) := by
    have hu : HasDerivAt (fun t => F (q.1,t,q.2.2)) (fderiv ℝ F q a) q.2.1 :=
      (h.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.2.1
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)))
    have hv : HasDerivAt (fun t => F (q.1,q.2.1,t)) (fderiv ℝ F q b) q.2.2 :=
      (h.differentiable (by norm_num) q).hasFDerivAt.comp_hasDerivAt q.2.2
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)))
    rw [density,hu.deriv,hv.deriv]
  simp_rw [he,det3]
  have hn := coord_continuous h.continuous
  have hd (v : ℝ × Plane) := coord_continuous
    ((h.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := v)))
  exact (((hn 0).mul (((hd a 1).mul (hd b 2)).sub
    ((hd a 2).mul (hd b 1)))).add
    ((hn 1).mul (((hd a 2).mul (hd b 0)).sub
    ((hd a 0).mul (hd b 2))))).add
    ((hn 2).mul (((hd a 0).mul (hd b 1)).sub
    ((hd a 1).mul (hd b 0))))

theorem parametric (g : ℝ × Plane → ℝ) (hg : Continuous g) :
    Continuous (fun s => (1 / (4 * π)) *
      ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2*π, g (s,θ,φ)) := by
  let f := fun q : ℝ × ℝ => fun φ => g (q.1,q.2,φ)
  have hc : Continuous (Function.uncurry f) :=
    hg.comp (show Continuous (fun a : (ℝ × ℝ) × ℝ => (a.1.1,a.1.2,a.2)) by fun_prop)
  have hi : Continuous (fun q => ∫ φ in (0:ℝ)..2*π, f q φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2*π)
  let k := fun s θ => ∫ φ in (0:ℝ)..2*π, f (s,θ) φ
  have hk : Continuous (Function.uncurry k) := hi
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hk 0 π)

theorem integral_of_family (Y : Type) (d : Y → Plane → ℝ) (w : ℝ → Y)
    (h : Continuous (fun q : ℝ × Plane => d (w q.1) q.2)) :
    Continuous (fun s => (1 / (4 * π)) *
      ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2*π, d (w s) (θ,φ)) :=
  parametric (fun q => d (w q.1) q.2) h

theorem degree_family (F : ℝ × Plane → Space) (h : ContDiff ℝ 2 F) :
    Continuous fun s => angularDegree (fun p => F (s,p)) := by
  let v : ℝ → Plane → Space := fun s p => F (s,p)
  have hc : Continuous (fun q : ℝ × Plane => density (v q.1) q.2) := density_family F h
  change Continuous (fun s => angularDegree (v s))
  unfold angularDegree area
  exact integral_of_family _ density v hc

theorem integer_constant (f : ℝ → ℝ) (hf : Continuous f) (hi : ∀ t, ∃ z : ℤ, f t = z)
    (s t : ℝ) : f s = f t := by
  suffices hh : IsLocallyConstant f from hh.apply_eq_of_preconnectedSpace s t
  refine (IsLocallyConstant.iff_eventually_eq f).mpr fun x => ?_
  filter_upwards [(hf.tendsto x).eventually (Metric.ball_mem_nhds (f x) zero_lt_one)] with y h
  obtain ⟨z,hz⟩ := hi x
  obtain ⟨w,hw⟩ := hi y
  rw [Real.dist_eq,hz,hw,abs_lt] at h
  have ha : (-1:ℤ) < w-z ∧ w-z < 1 := by exact_mod_cast h
  rw [hw,hz,show w = z by omega]

/-- Chords never pass through the origin, even on the extended line. -/
theorem chord_ne {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ -y) (s : ℝ) :
    (1-s) • x + s • y ≠ 0 := by
  intro he
  have hu := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_neg,norm_smul,norm_smul,hx,hy,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs] at hu
  have hm : s = 1/2 := by nlinarith [congrArg (fun z : ℝ => z^2) hu,sq_abs (1-s),sq_abs s]
  rw [hm,show (1:ℝ)-1/2=1/2 by norm_num,← smul_add,smul_eq_zero] at he
  exact h (eq_neg_of_add_eq_zero_left (he.resolve_left (by norm_num)))

def blend (f g : Sphere → Sphere) (q : ℝ × Plane) : Space :=
  direction ((1-q.1) • angularMap f q.2 + q.1 • angularMap g q.2)

theorem chord_invariant {f g : Sphere → Sphere} (hf : ContDiff ℝ 2 (angularMap f))
    (hg : ContDiff ℝ 2 (angularMap g)) (h : ∀ x, (f x : Space) ≠ -(g x : Space)) :
    degreeOnSphere f = degreeOnSphere g := by
  let v : ℝ × Plane → Space :=
    fun q => (1-q.1) • angularMap f q.2 + q.1 • angularMap g q.2
  have hn (q : ℝ × Plane) : v q ≠ 0 :=
    chord_ne (angularMap_norm f q.2) (angularMap_norm g q.2) (h (sphericalPoint q.2)) q.1
  have hv : ContDiff ℝ 2 v := ((contDiff_const.sub contDiff_fst).smul
    (hf.comp contDiff_snd)).add (contDiff_fst.smul (hg.comp contDiff_snd))
  have hs : ContDiff ℝ 2 (blend f g) :=
    ((hv.norm ℝ hn).inv (fun q => norm_ne_zero_iff.mpr (hn q))).smul hv
  have hi (s : ℝ) : ∃ z : ℤ, angularDegree (fun p => blend f g (s,p)) = z := by
    have hc (p q : Plane) (hp : spherical p.1 p.2 = spherical q.1 q.2) :
        blend f g (s,p) = blend f g (s,q) := by
      simp only [blend, angularMap_congr f hp, angularMap_congr g hp]
    exact angularDegree_integer _ (hs.comp (show ContDiff ℝ 2 (fun p : Plane => (s,p)) by fun_prop))
      (fun p => direction_unit (hn (s,p))) (fun u => hc _ _ (spherical_seam u))
      (fun u => hc _ _ (spherical_north u)) (fun u => hc _ _ (spherical_south u))
  have hh := integer_constant _ (degree_family _ hs) hi 0 1
  simpa only [degreeOnSphere,blend,direction,sub_zero,sub_self,zero_smul,add_zero,zero_add,
    one_smul,angularMap_norm,inv_one] using hh

theorem close_invariant {f g : Sphere → Sphere} (hf : ContDiff ℝ 2 (angularMap f))
    (hg : ContDiff ℝ 2 (angularMap g)) (h : ∀ x, dist (f x) (g x) < 2) :
    degreeOnSphere f = degreeOnSphere g := by
  apply chord_invariant hf hg
  intro x hx
  have hn : ‖(g x : Space)‖ = 1 := by simp
  have he : dist (f x : Space) (g x : Space) < 2 := h x
  rw [dist_eq_norm,hx,show -(g x : Space) - (g x : Space) = -((g x : Space) + (g x : Space)) by abel,
      norm_neg, ← two_smul ℝ,norm_smul,hn] at he
  norm_num at he

end SeedCore.V5.B3Continuous

namespace SeedCore.V5.B3Continuous
open SeedCore.V5.B3Int Filter Topology
open scoped Manifold ContDiff

theorem unit (x : Sphere) : ‖(x : Space)‖ = 1 := by
  simp

theorem normalize_estimate {v z : Space} (hv : v ≠ 0) (hz : ‖z‖ = 1) :
    dist (direction v) z ≤ 2 * dist v z := by
  have he : ‖v‖ • direction v = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  have h : dist (direction v) v ≤ dist v z := by
    calc
      _ = ‖(1-‖v‖) • direction v‖ := by rw [sub_smul, one_smul, he, dist_eq_norm]
      _ = |‖v‖-‖z‖| := by
        rw [norm_smul,direction_unit hv,mul_one,Real.norm_eq_abs,abs_sub_comm,hz]
      _ ≤ dist v z := by rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
  exact (dist_triangle _ _ _).trans ((add_le_add_left h _).trans_eq (two_mul _).symm)

abbrev Maps := C(Sphere,Sphere)
def Nearby (f : Maps) (g : Sphere → Sphere) :=
  ContDiff ℝ 2 (angularMap g) ∧ ∀ x, dist (g x) (f x) < 1/2

theorem approximate (f : Maps) : ∃ g, Nearby f g := by
  let _ : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hf : Continuous (fun x => (f x : Space)) := continuous_subtypeVal.comp f.continuous
  obtain ⟨g,hg,_⟩ := hf.exists_contMDiff_approx (𝓡 2) 2
    (continuous_const (y := (1/4:ℝ))) (fun _ => by norm_num)
  have hn (x : Sphere) : g x ≠ 0 := by
    intro he
    have hh := hg x
    rw [he,dist_zero_left,unit] at hh
    norm_num at hh
  let u := fun x => (⟨direction (g x),by
    rw [Metric.mem_sphere,dist_zero_right,direction_unit (hn x)]⟩ : Sphere)
  have hu : ContDiff ℝ 2 (angularMap u) :=
    direction_smooth (g.contMDiff.comp sphericalPoint_smooth).contDiff
      (fun p => hn (sphericalPoint p))
  refine ⟨u,hu,fun x => ?_⟩
  have h := (normalize_estimate (hn x) (unit (f x))).trans_lt
    (mul_lt_mul_of_pos_left (hg x) (by norm_num : (0:ℝ)<2))
  exact h.trans_eq (by norm_num)

def topDegree (f : Maps) := degreeOnSphere (approximate f).choose

theorem degree_agrees (f : Maps) {g : Sphere → Sphere} (h : Nearby f g) :
    topDegree f = degreeOnSphere g := by
  obtain ⟨hs,hx⟩ := (approximate f).choose_spec
  apply close_invariant hs h.1
  intro x
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hx x)
    ((dist_comm _ _).trans_lt (h.2 x))).trans (by norm_num))

theorem integer (f : Maps) : ∃! z : ℤ, topDegree f = z := by
  let g := (approximate f).choose
  have hg := (approximate f).choose_spec.1
  obtain ⟨z,hz⟩ := angularDegree_integer (angularMap g) hg (angularMap_norm g)
    (fun θ => angularMap_congr g (spherical_seam θ)) (fun φ => angularMap_congr g (spherical_north φ))
    (fun φ => angularMap_congr g (spherical_south φ))
  have hh : topDegree f = z := hz
  exact ⟨z,hh,fun w hw => Int.cast_injective (hw.symm.trans hh)⟩

theorem integral_eq (f : Maps) (hf : ContMDiff (𝓡 2) (𝓡 2) 2 (f : Sphere → Sphere)) :
    topDegree f = degreeOnSphere f :=
  degree_agrees f ⟨angularMap_smooth hf,fun x => by simp⟩

theorem local_degree : IsLocallyConstant topDegree := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun f => ?_
  filter_upwards [Metric.ball_mem_nhds f (by norm_num : (0:ℝ)<1/2)] with g h
  obtain ⟨hs,hx⟩ := (approximate f).choose_spec
  obtain ⟨ht,hy⟩ := (approximate g).choose_spec
  apply close_invariant ht hs
  intro x
  have hz : dist (g x) (f x) < 1/2 := (ContinuousMap.dist_apply_le_dist x).trans_lt h
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hy x) ((dist_triangle _ _ _).trans_lt
    (add_lt_add hz ((dist_comm _ _).trans_lt (hx x))))).trans (by norm_num))

/-- The parameter space can be any connected topological space. -/
theorem connected_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (F : C(X,Maps))
    (a b : X) : topDegree (F a) = topDegree (F b) :=
  (local_degree.comp_continuous F.continuous).apply_eq_of_preconnectedSpace a b

theorem invariant {f g : Maps} (H : ContinuousMap.Homotopy f g) : topDegree f = topDegree g := by
  simpa only [ContinuousMap.Homotopy.curry_zero,ContinuousMap.Homotopy.curry_one] using
    connected_family H.curry 0 1

/-- Only the endpoints must have second derivatives. -/
theorem continuous_deformation {f g : Maps} (H : ContinuousMap.Homotopy f g)
    (hf : ContMDiff (𝓡 2) (𝓡 2) 2 (f : Sphere → Sphere))
    (hg : ContMDiff (𝓡 2) (𝓡 2) 2 (g : Sphere → Sphere)) :
    degreeOnSphere f = degreeOnSphere g := by
  rw [← integral_eq f hf,← integral_eq g hg]
  exact invariant H

end SeedCore.V5.B3Continuous

namespace SeedCore.V5.B3Continuous
open SeedCore.V5.B3Int Filter Topology

/-- On any connected radial interval disjoint from the zeros, there is a
single integer, valid at every radius where the angular derivatives exist.
Regularity in the radial variable is not needed. -/
theorem annulus (Φ : Space → Space) (S : Set ℝ) (hc : IsPreconnected S)
    (hne : S.Nonempty) (hp : ∀ s ∈ S, 0 ≤ s)
    (h : ContinuousOn Φ {x | ‖x‖ ∈ S}) (hn : ∀ x, ‖x‖ ∈ S → Φ x ≠ 0) :
    ∃ z : ℤ, ∀ R ∈ S, ContDiff ℝ 2 (onRadius R Φ) →
      degreeAt R (fun x => direction (Φ x)) = z ∧ weightedDegree (onRadius R Φ) = z := by
  let _ := Subtype.preconnectedSpace hc
  let point := fun p : S × Sphere => (p.1:ℝ) • (p.2:Space)
  have hc' : Continuous point := by unfold point; fun_prop
  have hm (p : S × Sphere) : ‖point p‖ ∈ S := by
    unfold point
    rw [norm_smul,unit,mul_one,Real.norm_of_nonneg (hp _ p.1.property)]
    exact p.1.property
  have hs : Continuous (fun p => Φ (point p)) :=
    h.comp_continuous hc' (fun p => hm p)
  have hf : Continuous (fun p => direction (Φ (point p))) :=
    (hs.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hn _ (hm p)))).smul hs
  have hu (p : S × Sphere) : direction (Φ (point p)) ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,direction_unit (hn _ (hm p))]
  let F : C(S × Sphere,Sphere) := ⟨fun p => ⟨_,hu p⟩,hf.subtype_mk _⟩
  obtain ⟨R₀,h₀⟩ := hne
  obtain ⟨z,hz,_⟩ := integer (F.curry ⟨R₀,h₀⟩)
  refine ⟨z,fun R hR hd => ?_⟩
  have hh : topDegree (F.curry ⟨R,hR⟩) = z :=
    (connected_family F.curry _ _).trans hz
  have hv (p : Plane) : onRadius R Φ p ≠ 0 := hn _ (hm (⟨R,hR⟩,sphericalPoint p))
  have hg := degree_agrees (F.curry ⟨R,hR⟩) (g := F.curry ⟨R,hR⟩)
    ⟨direction_smooth hd hv,fun x => by simp⟩
  exact ⟨hg.symm.trans hh,(weightedDegree_eq hd hv).trans (hg.symm.trans hh)⟩

theorem degree_at_infinity (Φ : Space → Space) (h : ContDiff ℝ 2 Φ)
    (hu : Tendsto (fun x => ‖Φ x‖) (cocompact Space) (𝓝 1)) :
    ∃ z : ℤ, ∀ᶠ R in atTop, degreeAt R (fun x => direction (Φ x)) = z ∧
      weightedDegree (onRadius R Φ) = z := by
  have he := hu.eventually (lt_mem_nhds zero_lt_one)
  rw [← comap_dist_left_atTop_eq_cocompact (0:Space),eventually_comap] at he
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  have hn (x : Space) (hx : ‖x‖ ∈ Set.Ici (max 1 R)) : Φ x ≠ 0 :=
    norm_pos_iff.mp (hR ‖x‖ ((le_max_right _ R).trans hx) x (dist_zero_left x))
  have hp (s : ℝ) (hs : s ∈ Set.Ici (max 1 R)) : 0 < s :=
    zero_lt_one.trans_le ((le_max_left 1 R).trans hs)
  obtain ⟨z,hz⟩ := annulus Φ _ isPreconnected_Ici Set.nonempty_Ici
    (fun s hs => (hp s hs).le) h.continuous.continuousOn hn
  exact ⟨z,(eventually_ge_atTop (max 1 R)).mono fun s hs =>
    hz _ hs (onRadius_smooth (hp s hs) h.contDiffOn)⟩

theorem constant_zero (Φ : Space → Space) : weightedDegree (onRadius 0 Φ) = 0 := by
  simp [weightedDegree,density,det3,onRadius]

/-- A nonzero measured charge forces a zero of the continuous extension.
The proof never differentiates the field inside the ball. -/
theorem forced_zero (Φ : Space → Space) {R : ℝ} (hR : 0 < R)
    (h : ContinuousOn Φ (Metric.closedBall 0 R))
    (hs : ContDiff ℝ 2 (onRadius R Φ))
    (hn : ∀ x, ‖x‖ = R → Φ x ≠ 0)
    (hz : weightedDegree (onRadius R Φ) ≠ 0) :
    ∃ x : Space, ‖x‖ < R ∧ Φ x = 0 := by
  by_contra! hne
  have hh (x : Space) (hx : ‖x‖ ∈ Set.Icc 0 R) : Φ x ≠ 0 :=
    hx.2.eq_or_lt.elim (hn x) (hne x)
  obtain ⟨z,hz'⟩ := annulus Φ (Set.Icc 0 R) isPreconnected_Icc
    (Set.nonempty_Icc.mpr hR.le) (fun _ hs => hs.1)
    (h.mono fun x hx => by rw [Metric.mem_closedBall,dist_zero_right]; exact hx.2) hh
  have h₀ : ContDiff ℝ 2 (onRadius 0 Φ) := by
    unfold onRadius
    simp only [zero_smul]
    exact contDiff_const
  exact hz ((hz' R (Set.right_mem_Icc.mpr hR.le) hs).2.trans
    ((hz' 0 (Set.left_mem_Icc.mpr hR.le) h₀).2.symm.trans (constant_zero Φ)))

end SeedCore.V5.B3Continuous

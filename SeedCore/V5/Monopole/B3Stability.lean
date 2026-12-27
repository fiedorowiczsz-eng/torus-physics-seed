import SeedCore.V5.Monopole.B3Continuity
import SeedCore.V5.Monopole.B3HomCartesian

/-!
Topological stability for arbitrary continuous perturbations of the
monopole boundary. The test for a forced Higgs zero uses no differentiability
of the perturbed field on the ball, even at its boundary.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B3Continuous

open SeedCore.V5.B3Int Filter Topology Real
open scoped Manifold ContDiff

open SeedCore.L5_BPSConnection

theorem same_degree (f : Sphere → Sphere) : degreeOnSphere f = B3Hom.degreeS2 f := rfl
theorem same_on (R : ℝ) (Φ : Space → Space) : degreeAt R Φ = B3Hom.degreeOn Φ R := rfl

theorem identity : topDegree (ContinuousMap.id Sphere) = 1 := by
  rw [integral_eq _ contMDiff_id,same_degree]
  exact B3Hom.degreeS2_id

theorem constant (y : Sphere) : topDegree (ContinuousMap.const Sphere y) = 0 := by
  rw [integral_eq _ contMDiff_const]
  change degreeOnSphere (fun _ => y) = 0
  simp [degreeOnSphere,angularDegree,area,density,angularMap,det3]

theorem normalized (x : Sphere) : direction (x : Space) = x := by
  rw [direction,unit,inv_one,one_smul]

theorem chord (f g : Maps) (hne : ∀ x, (f x : Space) ≠ -(g x : Space)) :
    topDegree f = topDegree g := by
  let v := fun q : ℝ × Sphere => (1-q.1) • (f q.2 : Space) + q.1 • (g q.2 : Space)
  have hc : Continuous v := by
    have hu : Continuous (fun q : ℝ × Sphere => (f q.2 : Space)) :=
      continuous_subtypeVal.comp (f.continuous.comp continuous_snd)
    have hw : Continuous (fun q : ℝ × Sphere => (g q.2 : Space)) :=
      continuous_subtypeVal.comp (g.continuous.comp continuous_snd)
    exact ((continuous_const.sub continuous_fst).smul hu).add (continuous_fst.smul hw)
  have hn (p : ℝ × Sphere) : v p ≠ 0 :=
    chord_ne (unit (f p.2)) (unit (g p.2)) (hne _) p.1
  have hd : Continuous (fun p => direction (v p)) :=
    (hc.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hn p))).smul hc
  have hu (p) : direction (v p) ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,direction_unit (hn p)]
  let H : C(ℝ × Sphere,Sphere) := ⟨fun p => ⟨_,hu p⟩,hd.subtype_mk _⟩
  have h₀ : H.curry 0 = f := by
    ext x : 1
    apply Subtype.ext
    change direction (v (0,x)) = f x
    simp [v,normalized]
  have h₁ : H.curry 1 = g := by
    ext x : 1
    apply Subtype.ext
    change direction (v (1,x)) = g x
    simp [v,normalized]
  rw [← h₀,← h₁,connected_family H.curry 0 1]

theorem onto (f : Maps) (h : topDegree f ≠ 0) : Function.Surjective f := by
  intro y
  by_contra hn
  apply h
  refine (chord f (ContinuousMap.const Sphere (-y)) ?_).trans (constant _)
  intro x hx
  apply hn
  refine ⟨x,Subtype.ext ?_⟩
  change (f x : Space) = -(-(y:Space)) at hx
  rwa [neg_neg] at hx

theorem scaled {R : ℝ} (hR : 0 < R) (y : Sphere) :
    direction (R • (y : Space)) = y := by
  rw [direction,norm_smul,unit,mul_one,Real.norm_of_nonneg hR.le,inv_smul_smul₀ hR.ne']

theorem boundary_higgs {R : ℝ} (hR : 0 < R) (y : Sphere) :
    direction (higgsVector (R • (y : Space))) = y :=
  (B3Hom.normalized_higgsVector _).trans (scaled hR y)

theorem bps_integer {R : ℝ} (hR : 0 < R) :
    ∃! k : ℤ, k = 1 ∧ degreeAt R (fun x => direction (higgsVector x)) = k :=
  ⟨1,⟨rfl,by rw [Int.cast_one]; exact B3Hom.degreeOn_normalized_higgsVector hR⟩,fun _ h => h.1⟩

/-- Any sphere map which can be extended into the ball without a singularity
has degree zero. The parameter of the family is the physical radius. -/
theorem extend_zero (f : Maps) (Φ : Space → Space) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn Φ (Metric.closedBall 0 R))
    (hn : ∀ x, ‖x‖ ≤ R → Φ x ≠ 0)
    (hf : ∀ y : Sphere, direction (Φ (R • (y:Space))) = f y) :
    topDegree f = 0 := by
  let I := Set.Icc 0 R
  let p := fun q : I × Sphere => (q.1:ℝ) • (q.2:Space)
  have hp : Continuous p := by unfold p; fun_prop
  have hr (q : I × Sphere) : ‖p q‖ ≤ R := by
    unfold p
    rw [norm_smul,unit,mul_one,Real.norm_of_nonneg q.1.property.1]
    exact q.1.property.2
  have hd : Continuous (fun q => Φ (p q)) :=
    hc.comp_continuous hp (fun q => by rw [Metric.mem_closedBall,dist_zero_right]; exact hr q)
  have ha : Continuous (fun q => direction (Φ (p q))) :=
    (hd.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (hn _ (hr q)))).smul hd
  have hu (q) : direction (Φ (p q)) ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,direction_unit (hn _ (hr q))]
  let H : C(I × Sphere,Sphere) := ⟨fun q => ⟨_,hu q⟩,ha.subtype_mk _⟩
  let a : I := ⟨0,Set.left_mem_Icc.mpr hR.le⟩
  let b : I := ⟨R,Set.right_mem_Icc.mpr hR.le⟩
  let y : Sphere := ⟨direction (Φ 0),by
    rw [Metric.mem_sphere,dist_zero_right,direction_unit (hn 0 (by simpa using hR.le))]⟩
  have h₀ : H.curry a = ContinuousMap.const Sphere y := by
    ext x : 1
    apply Subtype.ext
    change direction (Φ (p (a,x))) = direction (Φ 0)
    simp [p,a]
  have h₁ : H.curry b = f := by
    ext x : 1
    exact Subtype.ext (hf x)
  let _ : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
  rw [← h₁,connected_family H.curry b a,h₀,constant]

/-- More generally, an angular defect with a nonzero topological degree
cannot be filled by a nowhere-zero Higgs field in the interior. -/
theorem protects (f : Maps) (h : topDegree f ≠ 0) (Φ : Space → Space) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn Φ (Metric.closedBall 0 R)) (hn : ∀ x, ‖x‖ = R → Φ x ≠ 0)
    (ha : ∀ y : Sphere, direction (Φ (R • (y:Space))) ≠ -(f y : Space)) :
    ∃ x : Space, ‖x‖ < R ∧ Φ x = 0 := by
  have hr (y : Sphere) : ‖R • (y:Space)‖ = R := by
    rw [norm_smul,unit,mul_one,Real.norm_of_nonneg hR.le]
  have hp : Continuous (fun y : Sphere => Φ (R • (y:Space))) :=
    hc.comp_continuous (show Continuous (fun y : Sphere => R • (y:Space)) by fun_prop)
      (fun y => by rw [Metric.mem_closedBall,dist_zero_right,hr])
  have hd : Continuous (fun y : Sphere => direction (Φ (R • (y:Space)))) :=
    (hp.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (hn _ (hr y)))).smul hp
  have hu (y : Sphere) : direction (Φ (R • (y:Space))) ∈ Metric.sphere (0:Space) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,direction_unit (hn _ (hr y))]
  let g : Maps := ⟨fun y => ⟨_,hu y⟩,hd.subtype_mk _⟩
  by_contra! hz
  exact h ((chord g f ha).symm.trans
    (extend_zero g Φ hR hc (fun x hx => hx.eq_or_lt.elim (hn x) (hz x)) (fun _ => rfl)))

theorem stable_bps_zero (Φ : Space → Space) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn Φ (Metric.closedBall 0 R)) (hn : ∀ x, ‖x‖ = R → Φ x ≠ 0)
    (ha : ∀ y : Sphere, direction (Φ (R • (y:Space))) ≠
      -direction (higgsVector (R • (y:Space)))) :
    ∃ x : Space, ‖x‖ < R ∧ Φ x = 0 := by
  refine protects (ContinuousMap.id Sphere) (by rw [identity]; exact one_ne_zero) Φ hR hc hn ?_
  intro y
  change direction (Φ (R • (y:Space))) ≠ -(y:Space)
  simpa only [boundary_higgs hR] using ha y

end SeedCore.V5.B3Continuous

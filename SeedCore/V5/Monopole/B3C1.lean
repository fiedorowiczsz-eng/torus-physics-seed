import SeedCore.V5.Monopole.B3Stability
import SeedCore.V5.Monopole.B3Quantized

/-!
Concordance of the classical C¹ charge of SEED and the continuous
homotopy invariant. Even for nonsmooth deformations we can evaluate
the endpoints by first derivatives alone.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Quantized

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped ContDiff
open B3Flux


open B3Continuous B3Flux.Trace

def radialBlend (f g : Space → Space) : SpatialFields :=
  ⟨fun _ _ => 0, fun x =>
    let s := (‖x‖^2 - 1)/3
    (1-s) • f (project x) + s • g (project x)⟩

theorem matching {f g : Space → Space} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hu : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1)
    (hv : ∀ x : Space, ‖x‖ = 1 → ‖g x‖ = 1)
    (hn : ∀ x : Space, ‖x‖ = 1 → f x ≠ -g x) :
    degree (fun θ φ => f (sphere θ φ)) = degree (fun θ φ => g (sphere θ φ)) := by
  have hp : ContDiff ℝ 1 project := project_smooth.of_le (by simp)
  have ht : ContDiff ℝ 1 (fun x : Space => (‖x‖^2-1)/3) :=
    (((show ContDiff ℝ 1 (id : Space → Space) from contDiff_id).norm_sq ℝ).sub
      (show ContDiff ℝ 1 (fun _ : Space => (1 : ℝ)) from contDiff_const)).div_const 3
  have hc : ContDiff ℝ 1 (radialBlend f g).higgs :=
    ((contDiff_const.sub ht).smul (hf.comp hp)).add (ht.smul (hg.comp hp))
  have he := sphereDegree_eq_of_annulus hc zero_le_one (by norm_num : (1:ℝ) ≤ 2)
    (fun x hx _ => by
      have hy := project_unit (show 1/2 ≤ ‖x‖ by linarith)
      exact chord_ne (hu _ hy) (hv _ hy) (hn _ hy) _)
  have hp₁ (x : Space) (hx : ‖x‖ = 1) : project x = x := by
    rw [project_eq (by linarith),hx,inv_one,one_smul]
  have hp₂ (x : Space) (hx : ‖x‖ = 1) : project ((2:ℝ) • x) = x := by
    have hh : ‖(2:ℝ) • x‖ = 2 := by rw [norm_smul,hx,mul_one]; norm_num
    rw [project_eq (by linarith),hh,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have he₁ : direction (radialBlend f g) 1 = fun θ φ => f (sphere θ φ) := by
    funext θ φ
    have hx := norm_sphere θ φ
    simp [direction,unitHiggs,radialBlend,hx,hp₁ _ hx,hu _ hx]
  have he₂ : direction (radialBlend f g) 2 = fun θ φ => g (sphere θ φ) := by
    funext θ φ
    have hx := norm_sphere θ φ
    have hh : ‖(2:ℝ) • sphere θ φ‖ = 2 := by rw [norm_smul,hx,mul_one]; norm_num
    simp [direction,unitHiggs,radialBlend,hh,hp₂ _ hx,hv _ hx,
      show ((2:ℝ)^2-1)/3 = 1 by norm_num]
  rw [sphereDegree,sphereDegree,he₁,he₂] at he
  exact he.symm

def restrictSphere (f : Space → Space) (hf : Continuous f)
    (hu : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1) : Maps :=
  ⟨fun x => ⟨f x,by rw [Metric.mem_sphere,dist_zero_right,hu _ (unit x)]⟩,
    (hf.comp continuous_subtypeVal).subtype_mk _⟩

theorem top_C1 {f : Space → Space} (hf : ContDiff ℝ 1 f)
    (hu : ∀ x : Space, ‖x‖ = 1 → ‖f x‖ = 1) :
    topDegree (restrictSphere f hf.continuous hu) =
      degree (fun θ φ => f (sphere θ φ)) := by
  obtain ⟨w,hw,hd,_⟩ := hf.continuous.exists_contDiff_approx 2
    (continuous_const (y := (1/4:ℝ))) (fun _ => by norm_num)
  let g := project ∘ w
  have hg : ContDiff ℝ 2 g := (project_smooth.of_le (by simp)).comp hw
  have hv (x : Space) (hx : ‖x‖ = 1) : 1/2 ≤ ‖w x‖ := by
    linarith [hu x hx,abs_le.mp (abs_norm_sub_norm_le (w x) (f x)),
      show ‖w x - f x‖ < 1/4 by rw [← dist_eq_norm]; exact hd x]
  have hg' (x : Space) (hx : ‖x‖ = 1) : ‖g x‖ = 1 := project_unit (hv x hx)
  have hh (x : Space) (hx : ‖x‖ = 1) : dist (g x) (f x) < 1/2 := by
    dsimp only [g,Function.comp_apply]
    rw [project_eq (hv x hx)]
    have hw' : w x ≠ 0 := norm_pos_iff.mp (by linarith [hv x hx])
    exact (normalize_estimate hw' (hu x hx)).trans_lt (by linarith [hd x])
  have hn (x : Space) (hx : ‖x‖ = 1) : f x ≠ -g x := by
    intro he
    have hs := hh x hx
    rw [he,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul,hg' _ hx] at hs
    norm_num at hs
  rw [matching hf (hg.of_le (by norm_num)) hu hg' hn,same_degree]
  exact degree_agrees _ (g := restrictSphere g hg.continuous hg')
    ⟨hg.comp B3Int.spherical_smooth,fun x => hh x (unit x)⟩

theorem top_trace (p : SpatialFields) (hp : ContDiff ℝ 1 p.higgs) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ x : Space, ‖x‖ = R → p.higgs x ≠ 0)
    (f : Maps) (hf : ∀ y : B3Int.Sphere, unitHiggs p (R • (y:Space)) = f y) :
    topDegree f = sphereDegree p R := by
  obtain ⟨g,hg,he⟩ := unitHiggs_extension hp (isCompact_sphere 0 R)
    (fun x hx => hu x (by simpa [Metric.mem_sphere] using hx))
  have hs (x : Space) (hx : ‖x‖ = 1) :
      g (R • x) = unitHiggs p (R • x) ∧ ‖g (R • x)‖ = 1 :=
    (he (R • x) (by rw [Metric.mem_sphere,dist_zero_right,norm_smul,hx,mul_one,
      Real.norm_of_nonneg hR])).self_of_nhds
  let G := fun x : Space => g (R • x)
  have hG : ContDiff ℝ 1 G := hg.comp (show ContDiff ℝ 1 (fun x : Space => R • x) by fun_prop)
  have hG' (x : Space) (hx : ‖x‖ = 1) : ‖G x‖ = 1 := (hs x hx).2
  have hm : restrictSphere G hG.continuous hG' = f := by
    ext x : 1
    exact Subtype.ext ((hs x (unit x)).1.trans (hf x))
  rw [← hm,top_C1 hG,sphereDegree]
  exact congrArg degree (by funext θ φ; exact (hs _ (norm_sphere θ φ)).1)

end SeedCore.V5.B3Quantized

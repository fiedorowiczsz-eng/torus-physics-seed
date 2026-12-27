import SeedCore.V5.Optics.B5RaySeed
import SeedCore.V5.Optics.B5RayFermat
import SeedCore.V5.Optics.B5BendIncoming

/-!
Inverse problem at infinity specified by the first variation alone.
Only exterior regularity is needed. The trajectory is an oriented
plane curve with no velocity variable among the unknowns.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Stationary
open SeedCore.V5.B5Ray SeedCore.V5.B5Bend
open Set Real Filter MeasureTheory Topology
open SeedCore.L5_SharpCFLAndFermatRay SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalStabilityAndRemainder SeedCore.L5_CFLInstabilityAndNonlinearFermat
open SeedCore.L5_SUNConfinementAndOpticalMetric SeedCore.L5_UnifiedEYMHPlebanski
open scoped ContDiff

variable {n dn : ℝ → ℝ} {b : ℝ}

def Crossing (n : ℝ → ℝ) (b c : ℝ) (x : ℝ → Plane) : Prop :=
  FermatArc (radial n) x ∧ (∀ t, c < ‖x t‖) ∧ Tendsto (coord 0 x) atBot atBot ∧
  Tendsto (coord 1 x) atBot (𝓝 b) ∧ Tendsto (coord 0 (deriv x)) atBot (𝓝 1) ∧
  Tendsto (coord 1 (deriv x)) atBot (𝓝 0)

def AtTurn (x : ℝ → Plane) : Prop := deriv (fun s => ‖x s‖) 0 = 0

def path (P : Incidence n dn b) (t : ℝ) : Plane :=
  WithLp.toLp 2 ![P.x t,P.y t]

theorem path_norm (P : Incidence n dn b) (t : ℝ) : ‖path P t‖ = P.r t := by
  rw [plane_norm]
  rfl

theorem path_rate (P : Incidence n dn b) (t : ℝ) :
    HasDerivAt (path P) (WithLp.toLp 2 ![P.vx t,P.vy t]) t :=
  plane_derivative.mpr ⟨(P.law t).2.2.1,(P.law t).2.2.2.1⟩

theorem path_vx (P : Incidence n dn b) : coord 0 (deriv (path P)) = P.vx := by
  funext t
  rw [coord,(path_rate P t).deriv]
  rfl

theorem path_vy (P : Incidence n dn b) : coord 1 (deriv (path P)) = P.vy := by
  funext t
  rw [coord,(path_rate P t).deriv]
  rfl

variable (E : Outer n dn b)

theorem index_contDiff : ContDiffOn ℝ 1 n (Ioi E.cut) := by
  change ContDiffOn ℝ (0+1) n _
  refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr ⟨?_,by simp,?_⟩
  · exact fun r hr => (E.deriv r (le_of_lt hr)).differentiableAt.differentiableWithinAt
  rw [contDiffOn_zero]
  exact (E.cont.mono Ioi_subset_Ici_self).congr fun r hr => (E.deriv r (le_of_lt hr)).deriv

theorem exterior_regular {p : Plane} (hp : E.cut < ‖p‖) :
    ContDiffAt ℝ 1 (radial n) p :=
  radial_contDiffAt (norm_pos_iff.mp (E.hcut.trans hp))
    ((index_contDiff E).contDiffAt (Ioi_mem_nhds hp))

theorem from_variation {x : ℝ → Plane} (h : Crossing n b E.cut x) :
    IsFermatSphericalRay n dn (coord 0 x) (coord 1 x)
      (coord 0 (deriv x)) (coord 1 (deriv x)) := by
  have he := h.2.1
  have hp (t) := E.n_pos (he t).le
  refine (seed_iff_ray fun t _ => E.deriv _ (he t).le).mpr ⟨?_,?_⟩
  · exact fun t => ⟨norm_pos_iff.mp (E.hcut.trans (he t)),(hp t).ne'⟩
  exact h.1.isRayOn (fun t => exterior_regular E (he t)) hp

theorem to_variation (hn : Tendsto n atTop (𝓝 1)) (P : Incidence n dn b) :
    Crossing n b E.cut (path P) := by
  let Q := P.toRay E hn
  have ht (t : ℝ) : E.cut < ‖path P t‖ := by rw [path_norm]; exact Q.outside t
  refine ⟨?_,ht,P.left,P.height,by rw [path_vx]; exact P.forward,
    by rw [path_vy]; exact P.transverse⟩
  have hc : ContDiff ℝ 1 (path P) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (path_rate P t).differentiableAt,?_⟩
    apply Differentiable.continuous (𝕜 := ℝ)
    intro t
    have hv := Q.velocity_diff t
    have ha : HasDerivAt (deriv (path P))
        (WithLp.toLp 2 ![deriv P.vx t,deriv P.vy t]) t := by
      rw [plane_derivative,path_vx,path_vy]
      exact ⟨hv.1.hasDerivAt,hv.2.hasDerivAt⟩
    exact ha.differentiableAt
  have hu (t : ℝ) : ‖deriv (path P) t‖ = 1 := by
    rw [(path_rate P t).deriv,plane_norm]
    change √(Q.vx t ^ 2 + Q.vy t ^ 2) = 1
    rw [Q.unit,sqrt_one]
  refine ⟨hc,hu,fun a b hab => ?_⟩
  have hs := regular_of_unit_speed (fun t => exterior_regular E (ht t))
    (fun t => E.n_pos (ht t).le) hc hu hab
  apply (stationary_iff_isRayOn hs (fun t _ => hu t)).mpr
  have hl : IsFermatSphericalRay n dn (coord 0 (path P)) (coord 1 (path P))
      (coord 0 (deriv (path P))) (coord 1 (deriv (path P))) := by
    rw [path_vx,path_vy]
    exact P.law
  have hr := ((seed_iff_ray fun t _ => E.deriv _ (ht t).le).mp hl).2
  exact fun t _ => hr t (mem_univ t)

end SeedCore.V5.B5Stationary

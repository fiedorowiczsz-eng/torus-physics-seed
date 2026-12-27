import SeedCore.V5.Optics.B5RayExterior
import SeedCore.V5.Optics.B5RaySeed
import SeedCore.V5.Optics.B5RayOpticalProfile

/-!
The SEED index with a singular horizon. The variational equation supplies
the derivatives required by the existing curvature theorem. For sufficiently
large angular momentum the exterior solution exists for all arc lengths.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval

open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_CFLInstabilityAndNonlinearFermat

variable {γ M R : ℝ} {x : ℝ → Plane} {q w : Plane}

theorem optical_exteriorIndex (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hR : 2 * M < R) :
    ExteriorIndex (opticalProfile γ M) R :=
  ⟨(optical_exterior_signs hγ hM hR).1,
    fun _ hr => opticalProfile_contDiffAt hγ hM (hR.trans_le hr),
    fun _ hr => opticalProfile_positive hγ hM (hR.trans_le hr)⟩

theorem optical_spatial_regular {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hr : 2 * M < ‖p‖) :
    ContDiffAt ℝ 2 (radial (opticalProfile γ M)) p :=
  (optical_exteriorIndex hγ hM hr).at_position le_rfl

/-- The local second-order problem is well posed for every exterior initial
position, independently of any global barrier estimate. -/
theorem local_optical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : E} (hγ : -1 ≤ γ) (hM : 0 ≤ M) (hr : 2 * M < ‖p‖)
    (v : E) (s : ℝ) :
    ∃ ε > (0 : ℝ), ∃! X : Ioo (s - ε) (s + ε) → E,
      ∃ y : ℝ → E, SecondOrderIVP (radial (opticalProfile γ M)) s p v
        (Ioo (s - ε) (s + ε)) y ∧ ∀ t : Ioo (s - ε) (s + ε), X t = y t :=
  existsUnique_local_secondOrder (optical_spatial_regular hγ hM hr)
    (opticalProfile_positive hγ hM hr) v s

theorem seed_optical_iff_of_exterior (hγ : -1 ≤ γ) (hM : 0 ≤ M)
    (he : ∀ t, 2 * M < ‖x t‖) :
    IsFermatSphericalRay (opticalProfile γ M) (opticalIndexRadialDeriv γ M)
      (coord 0 x) (coord 1 x) (coord 0 (deriv x)) (coord 1 (deriv x)) ↔
      IsRayOn (radial (opticalProfile γ M)) x (deriv x) univ := by
  rw [seed_iff_ray (fun t _ => opticalProfile_hasDerivAt hγ hM (he t))]
  exact and_iff_right (fun t => ⟨norm_pos_iff.mp (optical_exterior_signs hγ hM (he t)).1,
    (opticalProfile_positive hγ hM (he t)).ne'⟩)

/-- From stationarity on all compact segments to SEED's planar law. -/
theorem seed_optical_of_fermat (hγ : -1 ≤ γ) (hM : 0 ≤ M)
    (he : ∀ t, 2 * M < ‖x t‖) (hf : FermatArc (radial (opticalProfile γ M)) x) :
    IsFermatSphericalRay (fun r => opticalIndex γ (-M / r)) (opticalIndexRadialDeriv γ M)
      (coord 0 x) (coord 1 x) (coord 0 (deriv x)) (coord 1 (deriv x)) :=
  (seed_optical_iff_of_exterior hγ hM he).mpr
    (hf.isRayOn (fun t => (optical_spatial_regular hγ hM (he t)).of_le one_le_two)
      (fun t => opticalProfile_positive hγ hM (he t)))

/-- The curvature identity uses the derivative of the actual tangent.
No acceleration or optical-index rate is separately prescribed. -/
theorem optical_curvature_of_fermat (hγ : -1 ≤ γ) (hM : 0 ≤ M)
    (he : ∀ t, 2 * M < ‖x t‖) (hf : FermatArc (radial (opticalProfile γ M)) x) (s : ℝ) :
    coord 0 (deriv x) s * deriv (coord 1 (deriv x)) s -
      coord 1 (deriv x) s * deriv (coord 0 (deriv x)) s =
      (1 + γ) * M / (‖x s‖ ^ 3 * (1 - 2 * M / ‖x s‖) ^ 2 *
        opticalProfile γ M ‖x s‖ ^ 3) *
      angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
        (radial (opticalProfile γ M)) (x s) (deriv x s) := by
  have hn (t : ℝ) := optical_spatial_regular hγ hM (he t)
  have hp (t : ℝ) : 0 < radial (opticalProfile γ M) (x t) := opticalProfile_positive hγ hM (he t)
  have hr := hf.isRayOn (fun t => (hn t).of_le one_le_two) hp
  have hv := hr.velocity (fun t _ => (hn t).differentiableAt two_ne_zero)
    (fun t _ => hp t) s (mem_univ _)
  have hax := (plane_derivative.mp hv).1.differentiableAt.hasDerivAt
  have hay := (plane_derivative.mp hv).2.differentiableAt.hasDerivAt
  have hn' := index_hasDerivAt ((hn s).differentiableAt two_ne_zero)
    (hr s (mem_univ _)).1
  have hdn : HasDerivAt (fun t => opticalIndex γ
      (-M / Real.sqrt (coord 0 x t ^ 2 + coord 1 x t ^ 2)))
      ⟪∇ (radial (opticalProfile γ M)) (x s), deriv x s⟫ s := by
    simpa only [radial, opticalProfile, plane_norm, coord] using hn'
  have h := fermat_ray_opticalIndex_curvature γ M (seed_optical_of_fermat hγ hM he hf)
    hdn hax hay
  rw [← seed_angular, plane_norm]
  exact h

/-- A concrete sufficient threshold at 4M. The exterior condition and
stationarity are conclusions for the same unique path. -/
theorem global_optical_fermat (hγ : -1 ≤ γ) (hM : 0 < M) (hq : 4 * M < ‖q‖)
    (hw : ‖w‖ = 1)
    (hL : 16 * (2 + γ) * M ^ 2 <
      (angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
        (radial (opticalProfile γ M)) q w) ^ 2) (s : ℝ) :
    ∃! X : ℝ → Plane, X s = q ∧ deriv X s = w ∧
      FermatArc (radial (opticalProfile γ M)) X ∧ ∀ t, 4 * M < ‖X t‖ := by
  have hi := optical_exteriorIndex hγ hM.le (show 2 * M < 4 * M by linarith)
  refine existsUnique_exterior_fermat hi hq hw ?_ s
  rwa [opticalProfile_four_sq hγ hM, bouguerSq_plane]

/-- Global existence and uniqueness in SEED's unmodified predicate for
γ ≥ −1. A solution starting outside cannot cross the zero-index value
at the horizon in the totalized real formula used by the base. -/
theorem existsUnique_optical_seed (hγ : -1 ≤ γ) (hM : 0 < M) (hq : 4 * M < ‖q‖)
    (hw : ‖w‖ = 1)
    (hL : 16 * (2 + γ) * M ^ 2 <
      (angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
        (radial (opticalProfile γ M)) q w) ^ 2) (s : ℝ) :
    ∃! X : ℝ → Plane, X s = q ∧ deriv X s = w ∧
      IsFermatSphericalRay (fun r => opticalIndex γ (-M / r)) (opticalIndexRadialDeriv γ M)
        (coord 0 X) (coord 1 X) (coord 0 (deriv X)) (coord 1 (deriv X)) := by
  obtain ⟨X, ⟨hx, hv, hf, he⟩, _⟩ := global_optical_fermat hγ hM hq hw hL s
  have hX (t : ℝ) : 2 * M < ‖X t‖ := by linarith [he t]
  have hn (t : ℝ) := optical_spatial_regular hγ hM.le (hX t)
  have hp (t : ℝ) : 0 < radial (opticalProfile γ M) (X t) :=
    opticalProfile_positive hγ hM.le (hX t)
  have hr := hf.isRayOn (fun t => (hn t).of_le one_le_two) hp
  refine ⟨X, ⟨hx, hv, seed_optical_of_fermat hγ hM.le hX hf⟩, ?_⟩
  rintro Y ⟨hy, hw', hY⟩
  have hz : opticalProfile γ M (2 * M) = 0 := by
    rw [opticalProfile_eq, div_self (by positivity : 2 * M ≠ 0), sub_self,
      div_zero, Real.sqrt_zero]
  have hey := seed_radius_barrier (s := s) hY hz (by rw [hy]; linarith)
  have hr' := (seed_optical_iff_of_exterior hγ hM.le hey).mp hY
  have heq := hr.unique_of_regular hr' isOpen_univ isPreconnected_univ
    (fun t _ => hn t) (fun t _ => hp t) (mem_univ s) (hx.trans hy.symm) (hv.trans hw'.symm)
  exact funext fun t => (heq.1 (mem_univ t)).symm

end SeedCore.V5.B5Ray

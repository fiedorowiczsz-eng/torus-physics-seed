import SeedCore.V5.Optics.B5RayCentral
import SeedCore.V5.Optics.B5RayExterior
import SeedCore.V5.Optics.B5RaySeed

/-!
Sharp global statements for a spherical medium defined only at positive
radii. If r ρ(r) tends to zero at the centre, every nonradial initial
direction admits a global exterior ray. Conversely any complete unit-speed
ray which stays in the punctured space has nonzero angular momentum.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter SeedCore.L5_SharpCFLAndFermatRay
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → ℝ} {q w : E}

/-- A small forbidden sphere follows from the limiting optical radius. -/
theorem exists_inner_barrier (hρ : Tendsto (fun r => ρ r * r) (𝓝[>] 0) (𝓝 0))
    (hL : 0 < bouguerSq ρ q w) :
    ∃ R : ℝ, 0 < R ∧ R < ‖q‖ ∧ (ρ R * R) ^ 2 < bouguerSq ρ q w := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp [bouguerSq] at hL
  have hs : Tendsto (fun r => (ρ r * r) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using hρ.pow 2
  have h₁ : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  have h₂ : ∀ᶠ R : ℝ in 𝓝[>] 0, R < ‖q‖ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr hq))
  exact (h₁.and (h₂.and (hs.eventually (gt_mem_nhds hL)))).exists

variable [FiniteDimensional ℝ E]

/-- Classification of the genuine variational problem in the punctured
space. This includes profiles with no finite limit at zero. -/
theorem existsUnique_punctured_fermat_iff
    (hn : ∀ r : ℝ, 0 < r → ContDiffAt ℝ 2 ρ r)
    (hp : ∀ r : ℝ, 0 < r → 0 < ρ r)
    (hρ : Tendsto (fun r => ρ r * r) (𝓝[>] 0) (𝓝 0)) (q : E) (hw : ‖w‖ = 1) (s : ℝ) :
    (∃! x : ℝ → E, x s = q ∧ deriv x s = w ∧ FermatArc (radial ρ) x ∧
      ∀ t, x t ≠ 0) ↔ 0 < bouguerSq ρ q w := by
  constructor
  · rintro ⟨x, ⟨hx, hv, hf, he⟩, _⟩
    have hc (t : ℝ) := radial_contDiffAt (he t) (hn _ (norm_pos_iff.mpr (he t)))
    have hp' (t : ℝ) : 0 < radial ρ (x t) := hp _ (norm_pos_iff.mpr (he t))
    have hr := hf.isRayOn (fun t => (hc t).of_le one_le_two) hp'
    have hL := (hr.avoids_iff_bouguerSq_pos
      (fun t => (hc t).differentiableAt two_ne_zero) hp' (hf.2.1 s)).mp he
    rwa [hx, hv] at hL
  · intro hL
    obtain ⟨R, hR, hq, hgap⟩ := exists_inner_barrier hρ hL
    have hi : ExteriorIndex ρ R := ⟨hR, fun r hr => hn r (hR.trans_le hr),
      fun r hr => hp r (hR.trans_le hr)⟩
    obtain ⟨x, ⟨hx, hv, hf, he⟩, _⟩ := existsUnique_exterior_fermat hi hq hw hgap s
    have hc (t : ℝ) := hi.at_position (he t).le
    have hp' (t : ℝ) : 0 < radial ρ (x t) := hi.positive _ (he t).le
    have hr := hf.isRayOn (fun t => (hc t).of_le one_le_two) hp'
    refine ⟨x, ⟨hx, hv, hf, fun t => norm_pos_iff.mp (hR.trans (he t))⟩, ?_⟩
    rintro y ⟨hy, hv', hf', he'⟩
    have hr' := hf'.isRayOn
      (fun t => radial_contDiffAt (he' t) ((hn _ (norm_pos_iff.mpr (he' t))).of_le one_le_two))
      (fun t => hp _ (norm_pos_iff.mpr (he' t)))
    have heq := hr.unique_of_regular hr' isOpen_univ isPreconnected_univ (fun t _ => hc t)
      (fun t _ => hp' t) (mem_univ s) (hx.trans hy.symm) (hv.trans hv'.symm)
    exact funext fun t => (heq.1 (mem_univ t)).symm

/-- Two-way transfer for a possibly singular profile with no assumptions
at the centre. The initial data are shared between the two descriptions. -/
theorem punctured_seed_iff {q w : Plane} {s : ℝ} {x : ℝ → Plane}
    (hn : ∀ r : ℝ, 0 < r → ContDiffAt ℝ 2 ρ r)
    (hp : ∀ r : ℝ, 0 < r → 0 < ρ r) (hw : ‖w‖ = 1) :
    (x s = q ∧ deriv x s = w ∧ IsFermatSphericalRay ρ (deriv ρ)
      (coord 0 x) (coord 1 x) (coord 0 (deriv x)) (coord 1 (deriv x))) ↔
      x s = q ∧ deriv x s = w ∧ FermatArc (radial ρ) x ∧ ∀ t, x t ≠ 0 := by
  have hd (t : ℝ) (ht : x t ≠ 0) : HasDerivAt ρ (deriv ρ ‖x t‖) ‖x t‖ :=
    ((hn _ (norm_pos_iff.mpr ht)).differentiableAt two_ne_zero).hasDerivAt
  have hc (t : ℝ) (ht : x t ≠ 0) := radial_contDiffAt ht (hn _ (norm_pos_iff.mpr ht))
  have hp' (t : ℝ) (ht : x t ≠ 0) : 0 < radial ρ (x t) := hp _ (norm_pos_iff.mpr ht)
  rw [seed_iff_ray hd]
  constructor
  · rintro ⟨hx, hv, he, hr⟩
    have h₁ (t : ℝ) := hc t (he t).1
    have h₂ (t : ℝ) := hp' t (he t).1
    have hivp : SecondOrderIVP (radial ρ) s q w univ x :=
      (secondOrder_iff_ray (fun t _ => (h₁ t).differentiableAt two_ne_zero)
        (fun t _ => h₂ t)).mpr ⟨hx, hv, hr⟩
    exact ⟨hx, hv, hivp.fermatArc h₁ h₂ hw, fun t => (he t).1⟩
  · rintro ⟨hx, hv, hf, he⟩
    exact ⟨hx, hv, fun t => ⟨he t, (hp' t (he t)).ne'⟩,
      hf.isRayOn (fun t => (hc t (he t)).of_le one_le_two) (fun t => hp' t (he t))⟩

/-- Exact well-posedness criterion in the SEED convention. -/
theorem existsUnique_punctured_seed_iff {q w : Plane}
    (hn : ∀ r : ℝ, 0 < r → ContDiffAt ℝ 2 ρ r)
    (hp : ∀ r : ℝ, 0 < r → 0 < ρ r)
    (hρ : Tendsto (fun r => ρ r * r) (𝓝[>] 0) (𝓝 0)) (hw : ‖w‖ = 1) (s : ℝ) :
    (∃! x : ℝ → Plane, x s = q ∧ deriv x s = w ∧ IsFermatSphericalRay ρ (deriv ρ)
      (coord 0 x) (coord 1 x) (coord 0 (deriv x)) (coord 1 (deriv x))) ↔
      angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1) (radial ρ) q w ≠ 0 := by
  have he (x : ℝ → Plane) := punctured_seed_iff (q := q) (s := s) (x := x) hn hp hw
  have ht := existsUnique_punctured_fermat_iff hn hp hρ q hw s
  rw [bouguerSq_plane, sq_pos_iff] at ht
  rw [← ht]
  exact ⟨fun ⟨x, hx, hu⟩ => ⟨x, (he x).mp hx, fun y hy => hu y ((he y).mpr hy)⟩,
    fun ⟨x, hx, hu⟩ => ⟨x, (he x).mpr hx, fun y hy => hu y ((he y).mp hy)⟩⟩

end SeedCore.V5.B5Ray

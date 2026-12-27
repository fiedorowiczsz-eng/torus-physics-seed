import SeedCore.V5.Optics.B5RayBouguer
import SeedCore.V5.Optics.B5RayBarrier
import SeedCore.V5.Optics.B5RayFermat
import SeedCore.V5.Optics.B5RaySingular

/-!
Global exterior rays. A forbidden sphere is obtained by comparing the
initial squared optical angular momentum with (R n(R))². No monotonicity of
r n(r), no radial-velocity sign and no regularity inside the sphere are used.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter MeasureTheory Metric intervalIntegral
open scoped Topology RealInnerProductSpace ContDiff Gradient Interval


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ρ : ℝ → ℝ} {q w : E} {s R : ℝ}

/-- Regularity needed only at radii from R upwards. -/
structure ExteriorIndex (ρ : ℝ → ℝ) (R : ℝ) : Prop where
  radius : 0 < R
  smooth : ∀ r, R ≤ r → ContDiffAt ℝ 2 ρ r
  positive : ∀ r, R ≤ r → 0 < ρ r

theorem ExteriorIndex.at_position (h : ExteriorIndex ρ R) {p : E} (hp : R ≤ ‖p‖) :
    ContDiffAt ℝ 2 (radial ρ) p :=
  radial_contDiffAt (norm_pos_iff.mp (h.radius.trans_le hp)) (h.smooth _ hp)

section Bound

variable [CompleteSpace E] {I : Set ℝ} {φ : ℝ → E × E}

/-- A solution starting outside the forbidden sphere never meets it. -/
theorem exterior_bound (h : ExteriorIndex ρ R) (hq : R < ‖q‖) (hw : ‖w‖ = 1)
    (hL : (ρ R * R) ^ 2 < bouguerSq ρ q w)
    (hc : ChartSolution (rayField (radial ρ)) s (q, w) I φ) :
    ∀ t ∈ I, R < ‖(φ t).1‖ := by
  refine radius_barrier (r := fun t => ‖(φ t).1‖) (g := fun r => (ρ r * r) ^ 2)
    hc.isOpen hc.connected hc.initialTime
    (fun t ht => (field_position hc.solves t ht).continuousAt.norm)
    (((h.smooth R le_rfl).continuousAt.mul continuousAt_id).pow 2)
    (by simpa only [hc.initial] using hq) hL ?_
  intro J hsub ho hconn hs hreg t ht
  have hd (u : ℝ) (hu : u ∈ J) : DifferentiableAt ℝ (radial ρ) (φ u).1 :=
    (h.at_position (hreg u hu).le).differentiableAt two_ne_zero
  have hp (u : ℝ) (hu : u ∈ J) : 0 < radial ρ (φ u).1 := h.positive _ (hreg u hu).le
  have hr := (solves_iff_ray (φ := φ) hd hp).mp (hc.solves.mono hsub)
  have hv := hr.unit_speed ho hconn hd hp hs (by simpa only [hc.initial] using hw) t ht
  have he := hr.bouguerSq_conserved ho hconn hd hs ht
  rw [hc.initial] at he
  exact he.symm.trans_le (bouguerSq_le _ _ _ hv)

/-- Explicit state and speed estimates on every solution interval. -/
theorem exterior_estimates (h : ExteriorIndex ρ R) (hq : R < ‖q‖) (hw : ‖w‖ = 1)
    (hL : (ρ R * R) ^ 2 < bouguerSq ρ q w)
    (hc : ChartSolution (rayField (radial ρ)) s (q, w) I φ) (t : ℝ) (ht : t ∈ I) :
    R < ‖(φ t).1‖ ∧ dist (φ t).1 q ≤ dist t s ∧ ‖(φ t).2‖ = 1 := by
  have hb := exterior_bound h hq hw hL hc
  have hd (u : ℝ) (hu : u ∈ I) : DifferentiableAt ℝ (radial ρ) (φ u).1 :=
    (h.at_position (hb u hu).le).differentiableAt two_ne_zero
  have hp (u : ℝ) (hu : u ∈ I) : 0 < radial ρ (φ u).1 := h.positive _ (hb u hu).le
  have hr := (solves_iff_ray (φ := φ) hd hp).mp hc.solves
  have hv := hr.unit_speed hc.isOpen hc.connected hd hp hc.initialTime
    (by simpa only [hc.initial] using hw)
  have hd' := hr.distance_le hc.connected hv hc.initialTime ht
  rw [hc.initial] at hd'
  exact ⟨hb t ht, hd', hv t ht⟩

end Bound

variable [FiniteDimensional ℝ E]

/-- Compact control needs no values of the medium at radii smaller than R. -/
theorem compactControl_exterior (h : ExteriorIndex ρ R) (hq : R < ‖q‖) (hw : ‖w‖ = 1)
    (hL : (ρ R * R) ^ 2 < bouguerSq ρ q w) (s : ℝ) :
    CompactControl (rayField (radial ρ)) s (q, w) := by
  intro T _
  have hclosed : IsClosed {p : E | R ≤ ‖p‖} := isClosed_le continuous_const continuous_norm
  refine ⟨(closedBall q T ∩ {p | R ≤ ‖p‖}) ×ˢ closedBall (0 : E) 1,
    ((isCompact_closedBall _ _).inter_right hclosed).prod (isCompact_closedBall _ _),
    fun z hz => rayField_contDiffAt (h.at_position hz.1.2) (h.positive _ hz.1.2), ?_⟩
  intro J ψ hc t ht hT
  obtain ⟨hr, hd, hv⟩ := exterior_estimates h hq hw hL hc t ht
  exact ⟨⟨mem_closedBall.mpr (hd.trans hT.le), hr.le⟩,
    mem_closedBall.mpr (by rw [dist_zero_right]; exact hv.le)⟩

/-- A global Cauchy theorem with a possible singular core. All claims about
the trajectory follow from the strict barrier and the initial data. -/
theorem existsUnique_exterior_fermat (h : ExteriorIndex ρ R) (hq : R < ‖q‖)
    (hw : ‖w‖ = 1) (hL : (ρ R * R) ^ 2 < bouguerSq ρ q w) (s : ℝ) :
    ∃! x : ℝ → E, x s = q ∧ deriv x s = w ∧ FermatArc (radial ρ) x ∧
      ∀ t, R < ‖x t‖ := by
  obtain ⟨φ, ⟨hz, hφ⟩, hu⟩ := globalODE_of_compactControl
    (rayField_contDiffAt (z := (q, w)) (h.at_position hq.le) (h.positive _ hq.le))
    (compactControl_exterior h hq hw hL s)
  have hc : ChartSolution (rayField (radial ρ)) s (q, w) univ φ :=
    ⟨isOpen_univ, isPreconnected_univ, mem_univ _, hz, fun t _ => hφ t⟩
  have he (t : ℝ) := exterior_bound h hq hw hL hc t (mem_univ t)
  have hx := field_second_order hc.solves isOpen_univ (mem_univ s) hz
  have hf := hx.fermatArc (fun t => h.at_position (he t).le)
    (fun t => h.positive _ (he t).le) hw
  refine ⟨fun t => (φ t).1, ⟨hx.1, hx.2.1, hf, he⟩, ?_⟩
  rintro y ⟨hy, hv, hfy, hey⟩
  have hsy := (fermatArc_iff_secondOrder (x := y) (n := radial ρ) (q := q) (s := s)
    (fun t => h.at_position (hey t).le) (fun t => h.positive _ (hey t).le) hw).mp ⟨hy, hv, hfy⟩
  have heq := hu (fun t => (y t, deriv y t))
    ⟨Prod.ext hy hv, fun t => hsy.solves t (mem_univ t)⟩
  exact funext fun t => congrArg Prod.fst (congrFun heq t)

/-- Implicit-equation uniqueness also rules out other global momentum rays
for the same data, without any exterior restriction on the competitor. -/
theorem existsUnique_exterior_ray (h : ExteriorIndex ρ R) (hq : R < ‖q‖)
    (hw : ‖w‖ = 1) (hL : (ρ R * R) ^ 2 < bouguerSq ρ q w) (s : ℝ) :
    ∃! x : ℝ → E, x s = q ∧ deriv x s = w ∧ IsRayOn (radial ρ) x (deriv x) univ := by
  obtain ⟨x, ⟨hx, hv, hf, he⟩, _⟩ := existsUnique_exterior_fermat h hq hw hL s
  have hn (t : ℝ) := h.at_position (he t).le
  have hp (t : ℝ) : 0 < radial ρ (x t) := h.positive _ (he t).le
  have hr := hf.isRayOn (fun t => (hn t).of_le one_le_two) hp
  refine ⟨x, ⟨hx, hv, hr⟩, ?_⟩
  rintro y ⟨hy, hw', h'⟩
  have heq := hr.unique_of_regular h' isOpen_univ isPreconnected_univ
    (fun t _ => hn t) (fun t _ => hp t) (mem_univ s) (hx.trans hy.symm) (hv.trans hw'.symm)
  exact funext fun t => (heq.1 (mem_univ t)).symm

end SeedCore.V5.B5Ray

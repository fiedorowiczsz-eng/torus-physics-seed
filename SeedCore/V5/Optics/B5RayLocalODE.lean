import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
Tools for autonomous ODEs. Uniqueness is on the common time interval,
not an assertion about arbitrary extensions of a local curve outside it.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter Metric
open scoped Topology ContDiff NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : V → V} {φ ψ : ℝ → V} {I J : Set ℝ} {s : ℝ} {z : V}


/-- The underlying curves are defined on ℝ, but the equation is required
only where the solution is considered. -/
def SolvesOn (F : V → V) (φ : ℝ → V) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt φ (F (φ t)) t

theorem SolvesOn.mono (h : SolvesOn F φ I) (hJI : J ⊆ I) : SolvesOn F φ J :=
  fun t ht => h t (hJI ht)

theorem SolvesOn.continuousOn (h : SolvesOn F φ I) : ContinuousOn φ I :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

theorem SolvesOn.congr (h : SolvesOn F φ I) (ho : IsOpen I) (he : EqOn ψ φ I) :
    SolvesOn F ψ I := by
  intro t ht
  rw [he ht]
  exact (h t ht).congr_of_eventuallyEq (he.eventuallyEq_of_mem (ho.mem_nhds ht))

theorem SolvesOn.unique_near (hφ : SolvesOn F φ I) (hψ : SolvesOn F ψ I)
    (hi : I ∈ 𝓝 s) (hF : ContDiffAt ℝ 1 F (φ s)) (he : φ s = ψ s) :
    φ =ᶠ[𝓝 s] ψ := by
  obtain ⟨K, U, hu, hl⟩ := hF.exists_lipschitzOnWith
  have hs := mem_of_mem_nhds hi
  refine ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => U)
    (K := K) (Eventually.of_forall fun _ => hl) ?_ ?_ he
  · filter_upwards [hi, (hφ s hs).continuousAt.preimage_mem_nhds hu] with t ht hu'
    exact ⟨hφ t ht, hu'⟩
  · rw [he] at hu
    filter_upwards [hi, (hψ s hs).continuousAt.preimage_mem_nhds hu] with t ht hu'
    exact ⟨hψ t ht, hu'⟩

/-- Only the first solution has to be known to stay in the regular region. -/
theorem SolvesOn.unique (hφ : SolvesOn F φ I) (hψ : SolvesOn F ψ I)
    (ho : IsOpen I) (hc : IsPreconnected I)
    (hF : ∀ t ∈ I, ContDiffAt ℝ 1 F (φ t)) (hs : s ∈ I) (he : φ s = ψ s) :
    EqOn φ ψ I := by
  let U := {t | t ∈ I ∧ φ t = ψ t}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht, heq⟩
    have h := hφ.unique_near hψ (ho.mem_nhds ht) (hF t ht) heq
    exact inter_mem (ho.mem_nhds ht) h
  have heq : EqOn φ ψ U := fun _ ht => ht.2
  have hub : closure U ∩ I ⊆ U := by
    have hc' : EqOn φ ψ (closure U ∩ I) := heq.of_subset_closure
      (hφ.continuousOn.mono inter_subset_right) (hψ.continuousOn.mono inter_subset_right)
      (fun _ ht => ⟨subset_closure ht, ht.1⟩) inter_subset_left
    exact fun _ ht => ⟨ht.2, hc' ht⟩
  exact heq.mono (hc.subset_of_closure_inter_subset hu ⟨s, hs, hs, he⟩ hub)

/-- Patching on the overlap of two open intervals. -/
theorem SolvesOn.join (hφ : SolvesOn F φ I) (hψ : SolvesOn F ψ J)
    (ho : IsOpen I) (hc : IsPreconnected I) (ho' : IsOpen J) (hc' : IsPreconnected J)
    (hF : ∀ t ∈ I, ContDiffAt ℝ 1 F (φ t)) (hs : s ∈ I) (hs' : s ∈ J) (he : φ s = ψ s) :
    ∃ χ, EqOn χ φ I ∧ EqOn χ ψ J ∧ SolvesOn F χ (I ∪ J) := by
  classical
  have hu := (hφ.mono (inter_subset_left (t := J))).unique (hψ.mono inter_subset_right)
    (ho.inter ho') (hc.ordConnected.inter hc'.ordConnected).isPreconnected
    (fun t ht => hF t ht.1) ⟨hs, hs'⟩ he
  let χ : ℝ → V := fun t => if t ∈ I then φ t else ψ t
  have hi : EqOn χ φ I := fun t ht => ite_eq_left ht
  have hj : EqOn χ ψ J := by
    intro t ht
    by_cases h : t ∈ I
    · exact (hi h).trans (hu ⟨h, ht⟩)
    · exact ite_eq_right h
  exact ⟨χ, hi, hj, fun t ht => ht.elim ((hφ.congr ho hi) t) ((hψ.congr ho' hj) t)⟩

variable [CompleteSpace V]

/-- On one open interval through the initial time, the solution is unique
as a restriction to that interval. -/
theorem localODE (hF : ContDiffAt ℝ 1 F z) (s : ℝ) :
    ∃ ε > (0 : ℝ), ∃ φ : ℝ → V, φ s = z ∧ SolvesOn F φ (Ioo (s - ε) (s + ε)) ∧
      ∀ ψ, ψ s = z → SolvesOn F ψ (Ioo (s - ε) (s + ε)) →
        EqOn ψ φ (Ioo (s - ε) (s + ε)) := by
  obtain ⟨φ, hφ, r, hr, hd⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s
  have hs : s ∈ Ioo (s - r) (s + r) := by simp [hr]
  have hev : ∀ᶠ t in 𝓝 s, t ∈ Ioo (s - r) (s + r) ∧ ContDiffAt ℝ 1 F (φ t) := by
    rw [← hφ] at hF
    exact (isOpen_Ioo.eventually_mem hs).and
      ((hd s hs).continuousAt.eventually (hF.eventually (by simp)))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp hev
  rw [Real.ball_eq_Ioo] at h
  have ht : SolvesOn F φ (Ioo (s - ε) (s + ε)) := fun t h₁ => hd t (h t h₁).1
  refine ⟨ε, hε, φ, hφ, ht, fun ψ hψ hψ' => ?_⟩
  exact (ht.unique hψ' isOpen_Ioo isPreconnected_Ioo (fun t h₁ => (h t h₁).2)
    (show s ∈ Ioo (s - ε) (s + ε) by simp [hε]) (hφ.trans hψ.symm)).symm

/-- A common lifespan for data in a compact set of regular points, obtained
by applying Picard-Lindelöf on neighbourhoods and the compact tube lemma. -/
theorem uniformLocalODE {K : Set V} (hK : IsCompact K)
    (hF : ∀ z ∈ K, ContDiffAt ℝ 1 F z) :
    ∃ δ > (0 : ℝ), ∀ z ∈ K, ∀ s : ℝ, ∃ φ : ℝ → V, φ s = z ∧
      SolvesOn F φ (Ioo (s - δ) (s + δ)) := by
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K, ∀ s : ℝ, ∃ φ : ℝ → V, φ s = z ∧
      SolvesOn F φ (Ioo (s - δ) (s + δ)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    obtain ⟨ε, hε, a, r, L, C, hr, hp⟩ := IsPicardLindelof.of_contDiffAt_one (hF z hz)
    have h₁ : ∀ᶠ p : ℝ × V in 𝓝 ((0 : ℝ), z), p.1 < ε :=
      continuousAt_fst.eventually (gt_mem_nhds hε)
    have h₂ : ∀ᶠ p : ℝ × V in 𝓝 ((0 : ℝ), z), p.2 ∈ closedBall z (r : ℝ) :=
      continuousAt_snd.eventually (closedBall_mem_nhds z (show (0 : ℝ) < r from hr))
    filter_upwards [h₁, h₂] with p h₁' h₂'
    intro s
    obtain ⟨φ, hφ, hd⟩ := (hp s).exists_eq_forall_mem_Icc_hasDerivWithinAt h₂'
    refine ⟨φ, hφ, fun t ht => ?_⟩
    have ht' : t ∈ Ioo (s - ε) (s + ε) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hd t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp hev
  exact ⟨r / 2, half_pos hr, h (r / 2) (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)⟩

end SeedCore.V5.B5Ray

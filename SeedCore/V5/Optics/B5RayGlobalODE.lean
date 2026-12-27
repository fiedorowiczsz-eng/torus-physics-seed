import SeedCore.V5.Optics.B5RayLocalODE

/-!
Continuation of an autonomous ODE. On every bounded time interval, suppose
that all trajectories through the given initial point stay in one compact
subset of the region where the vector field is C¹. Reachable times then form
a nonempty open and closed subset of the time axis. Uniqueness makes the
solutions over distinct intervals agree, giving a genuine global solution.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter Metric
open scoped Topology ContDiff NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : V → V} {φ ψ : ℝ → V} {I J : Set ℝ} {s : ℝ} {z : V}


/-- A solution on an open interval containing the initial time. -/
structure ChartSolution (F : V → V) (s : ℝ) (z : V) (I : Set ℝ) (φ : ℝ → V) : Prop where
  isOpen : IsOpen I
  connected : IsPreconnected I
  initialTime : s ∈ I
  initial : φ s = z
  solves : SolvesOn F φ I

/-- An a priori estimate on arbitrary local solutions, not an existence claim. -/
def CompactControl (F : V → V) (s : ℝ) (z : V) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ K : Set V, IsCompact K ∧ (∀ y ∈ K, ContDiffAt ℝ 1 F y) ∧
    ∀ I φ, ChartSolution F s z I φ → ∀ t ∈ I, dist t s < T → φ t ∈ K

theorem ChartSolution.regular (h : ChartSolution F s z I φ) (hb : CompactControl F s z)
    (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ 1 F (φ t) := by
  obtain ⟨K, _, hr, hk⟩ := hb (dist t s + 1) (by positivity)
  exact hr _ (hk I φ h t ht (lt_add_one _))

theorem ChartSolution.agree (h : ChartSolution F s z I φ) (h' : ChartSolution F s z J ψ)
    (hb : CompactControl F s z) : EqOn φ ψ (I ∩ J) :=
  (h.solves.mono inter_subset_left).unique (h'.solves.mono inter_subset_right)
    (h.isOpen.inter h'.isOpen) (h.connected.ordConnected.inter h'.connected.ordConnected).isPreconnected
    (fun t ht => h.regular hb t ht.1) ⟨h.initialTime, h'.initialTime⟩
    (h.initial.trans h'.initial.symm)

theorem ChartSolution.extend (h : ChartSolution F s z I φ) (hb : CompactControl F s z)
    {t : ℝ} (ht : t ∈ I) (ht' : t ∈ J) (ho : IsOpen J) (hc : IsPreconnected J)
    (hψ : SolvesOn F ψ J) (he : ψ t = φ t) :
    ∃ χ, ChartSolution F s z (I ∪ J) χ := by
  obtain ⟨χ, hi, _, hd⟩ := h.solves.join hψ h.isOpen h.connected ho hc (h.regular hb)
    ht ht' he.symm
  exact ⟨χ, h.isOpen.union ho, h.connected.union t ht ht' hc, Or.inl h.initialTime,
    (hi h.initialTime).trans h.initial, hd⟩

/-- Reachability is defined using only finite portions of solutions. -/
def reachable (F : V → V) (s : ℝ) (z : V) : Set ℝ :=
  {t | ∃ I φ, ChartSolution F s z I φ ∧ t ∈ I}

theorem reachable_open (F : V → V) (s : ℝ) (z : V) : IsOpen (reachable F s z) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro t ⟨I, φ, h, ht⟩
  exact mem_of_superset (h.isOpen.mem_nhds ht) fun _ hu => ⟨I, φ, h, hu⟩

theorem global_of_reachable (hb : CompactControl F s z) (hr : ∀ t, t ∈ reachable F s z) :
    ∃! φ : ℝ → V, φ s = z ∧ ∀ t, HasDerivAt φ (F (φ t)) t := by
  change ∀ t : ℝ, ∃ I φ, ChartSolution F s z I φ ∧ t ∈ I at hr
  choose D γ hγ ht using hr
  let φ : ℝ → V := fun t => γ t t
  have he (t : ℝ) : EqOn φ (γ t) (D t) := by
    intro u hu
    exact (hγ u).agree (hγ t) hb ⟨ht u, hu⟩
  have hd (t : ℝ) : HasDerivAt φ (F (φ t)) t :=
    ((hγ t).solves.congr (hγ t).isOpen (he t)) t (ht t)
  refine ⟨φ, ⟨(hγ s).initial, hd⟩, ?_⟩
  rintro ψ ⟨hz, hψ⟩
  have h : ChartSolution F s z univ ψ :=
    ⟨isOpen_univ, isPreconnected_univ, mem_univ _, hz, fun t _ => hψ t⟩
  funext t
  exact h.agree (hγ t) hb ⟨mem_univ _, ht t⟩

variable [CompleteSpace V]

/-- At a finite boundary time a common local lifespan suffices to continue
from a nearby reachable time. No limit of derivatives at the boundary is needed. -/
theorem reachable_closed (hb : CompactControl F s z) : IsClosed (reachable F s z) := by
  apply isClosed_of_closure_subset
  intro t ht
  obtain ⟨K, hk, hF, hbound⟩ := hb (dist t s + 1) (by positivity)
  obtain ⟨δ, hδ, he⟩ := uniformLocalODE hk hF
  obtain ⟨u, ⟨I, φ, h, hu⟩, hd⟩ :=
    Metric.mem_closure_iff.mp ht (min δ 1) (lt_min hδ zero_lt_one)
  have hu' : dist u s < dist t s + 1 := by
    have d := (lt_min_iff.mp hd).2
    rw [dist_comm] at d
    linarith [dist_triangle u t s]
  obtain ⟨ψ, hψ, hψ'⟩ := he (φ u) (hbound I φ h u hu hu') u
  obtain ⟨χ, hχ⟩ := h.extend hb hu (show u ∈ Ioo (u - δ) (u + δ) by simp [hδ])
    isOpen_Ioo isPreconnected_Ioo hψ' hψ
  have hm : t ∈ ball u δ := (lt_min_iff.mp hd).1
  rw [Real.ball_eq_Ioo] at hm
  exact ⟨_, χ, hχ, Or.inr hm⟩

/-- Existence and uniqueness on the entire real line under compact control. -/
theorem globalODE_of_compactControl (hF : ContDiffAt ℝ 1 F z) (hb : CompactControl F s z) :
    ∃! φ : ℝ → V, φ s = z ∧ ∀ t, HasDerivAt φ (F (φ t)) t := by
  obtain ⟨ε, hε, φ, hz, hd, _⟩ := localODE hF s
  have hs : s ∈ Ioo (s - ε) (s + ε) := by simp [hε]
  have hr : s ∈ reachable F s z :=
    ⟨_, φ, ⟨isOpen_Ioo, isPreconnected_Ioo, hs, hz, hd⟩, hs⟩
  have hc : IsClopen (reachable F s z) := ⟨reachable_closed hb, reachable_open F s z⟩
  exact global_of_reachable hb (fun t => (hc.eq_univ ⟨s, hr⟩).symm ▸ mem_univ t)

end SeedCore.V5.B5Ray

import SeedCore.V5.Optics.B5RayGlobalODE
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Convex.Topology

/-!
Continuation of a strict radial inequality. A lower bound on a continuous
observable, established while the trajectory is exterior, rules out first
contact when the observable at the boundary is strictly smaller.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set Filter
open scoped Topology

theorem radius_barrier {I : Set ℝ} {s R L : ℝ} {r g : ℝ → ℝ}
    (ho : IsOpen I) (hc : IsPreconnected I) (hs : s ∈ I)
    (hr : ∀ t ∈ I, ContinuousAt r t) (hg : ContinuousAt g R)
    (hstart : R < r s) (hgap : g R < L)
    (hbound : ∀ J : Set ℝ, J ⊆ I → IsOpen J → IsPreconnected J → s ∈ J →
      (∀ t ∈ J, R < r t) → ∀ t ∈ J, L ≤ g (r t)) :
    ∀ t ∈ I, R < r t := by
  let U := {t | t ∈ I ∧ R < r t}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro u ⟨hi, hlt⟩
    exact inter_mem (ho.mem_nhds hi) ((hr u hi).eventually (lt_mem_nhds hlt))
  let J := connectedComponentIn U s
  have hj : IsOpen J := hu.connectedComponentIn
  have hcj : IsPreconnected J := isPreconnected_connectedComponentIn
  have hsub : J ⊆ U := connectedComponentIn_subset U s
  have hsj : s ∈ J := mem_connectedComponentIn ⟨hs, hstart⟩
  have hb := hbound J (fun _ ht => (hsub ht).1) hj hcj hsj (fun _ ht => (hsub ht).2)
  have he : closure J ∩ I ⊆ J := by
    rintro t ⟨ht, hi⟩
    have hu' : t ∈ U := by
      refine ⟨hi, ?_⟩
      rcases lt_trichotomy R (r t) with hlt | heq | hgt
      · exact hlt
      · have hc' : ContinuousAt g (r t) := heq ▸ hg
        have hgap' : g (r t) < L := heq ▸ hgap
        have hnear : ∀ᶠ u in 𝓝 t, g (r u) < L :=
          (hc'.comp (hr t hi)).eventually (gt_mem_nhds hgap')
        obtain ⟨u, h₁, h₂⟩ := mem_closure_iff_nhds.mp ht _ hnear
        exact ((hb u h₂).not_gt h₁).elim
      · have hnear : ∀ᶠ u in 𝓝 t, r u < R := (hr t hi).eventually (gt_mem_nhds hgt)
        obtain ⟨_, h₁, h₂⟩ := mem_closure_iff_nhds.mp ht _ hnear
        exact ((hsub h₂).2.not_gt h₁).elim
    have hpre : IsPreconnected (insert t J) :=
      hcj.subset_closure (subset_insert _ _) (insert_subset ht subset_closure)
    exact hpre.subset_connectedComponentIn (mem_insert_of_mem _ hsj)
      (insert_subset hu' hsub) (mem_insert _ _)
  have hall := hc.subset_of_closure_inter_subset hj ⟨s, hs, hsj⟩ he
  exact fun _ ht => (hsub (hall ht)).2

end SeedCore.V5.B5Ray

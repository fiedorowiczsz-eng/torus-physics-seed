import SeedCore.V5.Zeeman.B7Analytic

/-! Local two-sided motion of the simple chiral level and a null perturbation. -/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open Filter Topology
open scoped InnerProductSpace ContDiff

namespace SeedCore.V5.B7Applied
open B7Rel B7Wilson
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]


open B7Wilson.SimpleExample

namespace Tests

theorem crossing :
    ∃ e v δ, IsBranch ω (fun B => (family B).toLinearMap) 0 4 initial initial e v ∧
      0 < δ ∧ StrictAntiOn e (Metric.ball 0 δ) ∧
      ∀ B : ℝ, 0 < B → B < δ → e B < 4 ∧ 4 < e (-B) := by
  obtain ⟨e,v,hb,hd,_⟩ := analytic_simple
  have hn : ∀ᶠ B in 𝓝 (0:ℝ), deriv e B < 0 :=
    (hb.value_reg.analyticAt.deriv.continuousAt).eventually
      (gt_mem_nhds (show deriv e 0 < 0 by rw [hd.deriv]; norm_num))
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp
    (hn.and hb.value_reg.analyticAt.eventually_analyticAt)
  have hc : ContinuousOn e (Metric.ball 0 δ) :=
    fun x hx => (he (y := x) hx).2.continuousAt.continuousWithinAt
  have hh : StrictAntiOn e (Metric.ball 0 δ) :=
    strictAntiOn_of_deriv_neg (convex_ball _ _) hc (fun x hx => (he (y := x) (interior_subset hx)).1)
  refine ⟨e,v,δ,hb,hδ,hh,fun B hp hu => ?_⟩
  have h₀ : (0:ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have h₁ : B ∈ Metric.ball 0 δ := by simpa [Real.dist_eq,abs_of_pos hp] using hu
  have h₂ : -B ∈ Metric.ball 0 δ := by simpa [Real.dist_eq,abs_of_pos hp] using hu
  rw [← hb.value]
  exact ⟨hh h₀ h₁ hp,hh h₂ h₀ (neg_neg_of_pos hp)⟩

theorem null_source {m r q E s : ℝ} {Ψ : DiracField n} {A : LinkArray n}
    (hn : Ψ ≠ 0) (he : Eigen m r q A E Ψ)
    (hr : Module.finrank ℂ (Module.End.eigenspace (operator m r q A).toLinearMap (E:ℂ)) = 1)
    (hs : s^2 = 1) (hc : Chiral s Ψ) :
    ∃ e v, WilsonBranch ω m r q (path A 0) 0 E Ψ e v ∧ deriv e 0 = 0 := by
  obtain ⟨e,v,hb,_,_,hl⟩ := analytic_wilson hn he hr hs hc 0
  exact ⟨e,v,hb,abs_nonpos_iff.mp (by simpa using hl)⟩

theorem conflict_with_universal_cancellation :
    ¬∀ e v, IsBranch 1 (fun B => (family B).toLinearMap) 0 4 initial initial e v →
        Chiral 1 ((toHilbert box).symm initial) → deriv e 0 = 0 := by
  obtain ⟨e,v,hb,_,hn⟩ := counterexample
  exact fun h => hn (h e v hb initial_chiral)

end Tests
end SeedCore.V5.B7Applied

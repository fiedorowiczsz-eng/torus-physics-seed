import SeedCore.V5.Unification.UniData
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open Set Metric

/-- A fixed linear constraint is invariant if its defect vanishes initially
and the velocity is tangent on the entire image. No global existence or
a priori estimates for the projected equation are required. -/
theorem projection_invariant {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {F : X → X} (hF : ContDiff ℝ 1 F)
    (P : X →L[ℝ] X) (hP : ∀ x, P (F (P x)) = F (P x))
    {z : ℝ → X} (hz : ∀ t, HasDerivAt z (F (z t)) t) (h₀ : P (z 0) = z 0) :
    ∀ t, P (z t) = z t := by
  let G (x : X) := P (F x) - F x
  have hc : ContDiff ℝ 1 G := (P.contDiff.comp hF).sub hF
  have hx : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  intro t
  let T := |t|
  have hb := (isCompact_Icc (a := -T) (b := T)).image hx
  obtain ⟨R,hR⟩ := (hb.union (hb.image P.continuous)).isBounded.subset_closedBall (0 : X)
  obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : X) R) (isCompact_closedBall _ _)
  let f (s : ℝ) := P (z s) - z s
  have hd (s : ℝ) : HasDerivAt f (G (z s)) s :=
    (P.hasFDerivAt.comp_hasDerivAt s (hz s)).sub (hz s)
  have he (s : ℝ) (hs : s ∈ Icc (-T) T) : ‖G (z s)‖ ≤ (K : ℝ) * ‖f s‖ + 0 := by
    have H := hK.dist_le_mul (P (z s)) (hR (Or.inr ⟨z s,⟨s,hs,rfl⟩,rfl⟩))
      (z s) (hR (Or.inl ⟨s,hs,rfl⟩))
    rw [show G (P (z s)) = 0 by dsimp only [G]; rw [hP,sub_self],dist_zero_left,dist_eq_norm] at H
    exact H.trans_eq (add_zero _).symm
  have hr := symmetric_growth (T := T) (d := fun u => G (z u))
    (fun s _ => hd s) he t (abs_le.mp le_rfl)
  have hzero : f 0 = 0 := sub_eq_zero.mpr h₀
  rw [hzero,norm_zero,gronwallBound_ε0,zero_mul] at hr
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr (norm_nonneg _)))

/-- Uniqueness alone propagates the fixed set of an exact symmetry of
the full system. The transformation need not be linear. -/
theorem fixed_from_initial {X : Type} {S : X → X} {solves : (ℝ → X) → Prop}
    (hu : ∀ z w, solves z → solves w → z 0 = w 0 → z = w)
    (hS : ∀ z, solves z → solves (S ∘ z)) {z : ℝ → X} (h : solves z) :
    S (z 0) = z 0 ↔ ∀ t, S (z t) = z t :=
  ⟨fun h₀ => congrFun (hu _ _ (hS _ h) h h₀),fun h' => h' 0⟩

end SeedCore.V5.Product

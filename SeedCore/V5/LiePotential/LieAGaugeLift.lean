import SeedCore.V5.LiePotential.LieAInvariant

/-!
# Kiedy wszystkie lokalne zmiany cechowania podnoszą się do pełnego ruchu

Na krawędzi o różnych końcach można ustawić a = 0 przez dodanie gradientu.
Regularność takiego reprezentanta wymusza pełne wyrównanie prądu.
Na pętli własnej gradient znika i pozostaje rozróżnienie rang d exp.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM
open SeedCore.V5.B1Restrict (axis conjugate_alg currentAligned scalarBalanced scalarResidual
  axialSource)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {c : Couplings} {q : ℝ} {y : ℝ → JRState n}

def AlignedAt (u : SeedPair) (r q : ℝ) (s : JRState n) (a : Fin 3) (x : Sites n) : Prop :=
  ∀ K, IsSu2Alg K → jrCurrent K r (embed u q s.2.1) s.1 a x =
    axis u K * jrCurrent (blochHiggs u) r (embed u q s.2.1) s.1 a x

def StableCurrent (u : SeedPair) (r q : ℝ) (s : JRState n) : Prop :=
  ∀ a x, (after a x ≠ x ∨ s.2.1 a x = 0 ∨ Real.sin (q * s.2.1 a x) ≠ 0) →
    AlignedAt u r q s a x

omit [∀ a, NeZero (n a)] in
theorem gauge_axis (hu : normSq u = 1) (q : ℝ) (h : Sites n → ℝ)
    (x : Sites n) (K : Mat2) :
    axis u (SeedCore.L5_HopfEmbedding.residual u q h x * K * (SeedCore.L5_HopfEmbedding.residual u q h x)ᴴ) = axis u K := by
  obtain ⟨hg,hs⟩ := residual_stabilizes hu q h x
  have he := trPair_conjugate (adjoint_unitary hg) K (blochHiggs u)
  rw [hs] at he
  exact he

theorem aligned_pull (hu : normSq u = 1) (r q : ℝ) (h : Sites n → ℝ)
    (s : JRState n) (a : Fin 3) (x : Sites n) :
    AlignedAt u r q (axisGauge u q h s) a x → AlignedAt u r q s a x := by
  intro hj K hK
  have hU (y : Sites n) := adjoint_unitary (residual_stabilizes hu q h y).1
  have he (L : Mat2) := jrCurrent_gauge L r (embed u q s.2.1) s.1 (SeedCore.L5_HopfEmbedding.residual u q h) hU a x
  have hk := he K
  have hh := he (blochHiggs u)
  rw [embed_gauge hu] at hk hh
  rw [(residual_stabilizes hu q h x).2] at hh
  rw [← hk,← hh]
  have hv := hj _ (conjugate_alg (hU x) hK)
  rw [gauge_axis hu] at hv
  exact hv

theorem aligned_gauge_iff (hu : normSq u = 1) (r q : ℝ) (h : Sites n → ℝ)
    (s : JRState n) (a : Fin 3) (x : Sites n) :
    AlignedAt u r q (axisGauge u q h s) a x ↔ AlignedAt u r q s a x := by
  refine ⟨aligned_pull hu r q h s a x,fun hj => aligned_pull hu r q (-h) _ a x ?_⟩
  rw [gauge_add hu, neg_add_cancel, gauge_zero]
  exact hj

theorem balance_pull (hu : normSq u = 1) (c : Couplings) (q : ℝ) (h : Sites n → ℝ)
    (s : JRState n) :
    scalarBalanced u c.lam c.v c.gY (axisGauge u q h s).1 →
      scalarBalanced u c.lam c.v c.gY s.1 := by
  intro hs x K hK
  have hU := adjoint_unitary (residual_stabilizes hu q h x).1
  have hh := hs x _ (conjugate_alg hU hK)
  rw [scalarResidual,gauge_axis hu,axialSource,axisGauge] at hh
  simp only [onSpin_comm axial_linear, ← actSpinor_mul,
    Matrix.mul_assoc, hU.1, Matrix.mul_one] at hh
  rw [actSpinor_mul,jrInner_unitary hU] at hh
  exact hh

theorem balance_gauge_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ) (h : Sites n → ℝ)
    (s : JRState n) :
    scalarBalanced u c.lam c.v c.gY (axisGauge u q h s).1 ↔
      scalarBalanced u c.lam c.v c.gY s.1 := by
  refine ⟨balance_pull hu c q h s,fun hs => balance_pull hu c q (-h) _ ?_⟩
  rw [gauge_add hu, neg_add_cancel, gauge_zero]
  exact hs

theorem regular_all_gauges (hu : normSq u = 1) (r q : ℝ) (s : JRState n) :
    (∀ h, RegularAligned u r q (axisGauge u q h s).1 (axisGauge u q h s).2.1) ↔
      StableCurrent u r q s := by
  constructor
  · intro hj a x ha
    rcases ha with hn | hr
    · let h := fun y => if y = after a x then -s.2.1 a x else 0
      have hh : (axisGauge u q h s).2.1 a x = 0 := by
        simp [axisGauge,gaugeLinks,h,Ne.symm hn]
      exact aligned_pull hu r q h s a x (hj h a x (Or.inl hh))
    · have h0 := hj 0
      rw [gauge_zero] at h0
      exact h0 a x hr
  · intro hj h a x hr
    apply (aligned_gauge_iff hu r q h s a x).mpr
    apply hj
    by_cases hn : after a x = x
    · right
      simpa only [axisGauge,gaugeLinks,hn,sub_self,add_zero] using hr
    exact Or.inl hn

/-- Równoważność uwzględnia wszystkie dodatnie okresy, także nᵢ = 1. -/
theorem all_gauge_lifts_iff (hu : normSq u = 1) (hq : q ≠ 0) (hd : Reduced c u q y) :
    (∀ h, orbit c q (axisLift u (axisGauge u q h (y 0))) =
      fun t => axisLift u (axisGauge u q h (y t))) ↔
    (∀ t, StableCurrent u c.r q (y t)) ∧
    (∀ t, scalarBalanced u c.lam c.v c.gY (y t).1) := by
  constructor
  · intro hl
    have hh (h : Sites n → ℝ) := (orbit_lift_iff hu (hd.gauge hu h)).mp (hl h)
    refine ⟨fun t => (regular_all_gauges hu _ _ _).mp fun h => ((hh h).1 t).resolve_left hq,
      fun t => (balance_gauge_iff hu c q 0 _).mp ((hh 0).2 t)⟩
  · rintro ⟨hj,hs⟩ h
    apply (orbit_lift_iff hu (hd.gauge hu h)).mpr
    exact ⟨fun t => Or.inr ((regular_all_gauges hu _ _ _).mpr (hj t) h),
      fun t => (balance_gauge_iff hu c q h _).mpr (hs t)⟩

theorem after_distinct (hn : ∀ a, 1 < n a) (a : Fin 3) (x : Sites n) : after a x ≠ x := by
  intro he
  have hh : x a + 1 = x a := by
    simpa only [after,Function.update_self] using congrFun he a
  have h1 : (1 : Fin (n a)) = 0 := add_left_cancel (hh.trans (add_zero _).symm)
  have h0 := congrArg Fin.val h1
  rw [Fin.val_one',Nat.mod_eq_of_lt (hn a),Fin.val_zero] at h0
  exact Nat.one_ne_zero h0

theorem stable_iff_aligned (hn : ∀ a, 1 < n a) (u : SeedPair) (r q : ℝ) (s : JRState n) :
    StableCurrent u r q s ↔ currentAligned u r (embed u q s.2.1) s.1 :=
  ⟨fun h a x => h a x (Or.inl (after_distinct hn a x)),fun h a x _ => h a x⟩

/-- Na torusie bez pętli własnych wymaganie wszystkich przedstawicieli
cechowania prowadzi dokładnie do warunków 36A. -/
theorem nonloop_gauge_lifts_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hn : ∀ a, 1 < n a) (hd : Reduced c u q y) :
    (∀ h, orbit c q (axisLift u (axisGauge u q h (y 0))) =
      fun t => axisLift u (axisGauge u q h (y t))) ↔
    (∀ t, currentAligned u c.r (embed u q (y t).2.1) (y t).1) ∧
    (∀ t, scalarBalanced u c.lam c.v c.gY (y t).1) := by
  rw [all_gauge_lifts_iff hu hq hd]
  simp only [stable_iff_aligned hn]

theorem Reduced.all_lifts (hd : Reduced c u q y) (hu : normSq u = 1)
    (hj : ∀ t, currentAligned u c.r (embed u q (y t).2.1) (y t).1)
    (hs : ∀ t, scalarBalanced u c.lam c.v c.gY (y t).1) (h : Sites n → ℝ) :
    orbit c q (axisLift u (axisGauge u q h (y 0))) =
      fun t => axisLift u (axisGauge u q h (y t)) :=
  (hd.gauge hu h).lift_orbit hu
    (fun t a x => (aligned_gauge_iff hu c.r q h (y t) a x).mpr (hj t a x))
    (fun t => (balance_gauge_iff hu c q h (y t)).mpr (hs t)) rfl

end SeedCore.V5.LieA

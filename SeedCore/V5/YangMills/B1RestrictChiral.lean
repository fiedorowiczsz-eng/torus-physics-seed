import SeedCore.V5.YangMills.B1RestrictOneFlow

/-!
# Ostrość założenia o członie chiralnym

Porównujemy tę samą drogę pól i te same parametry m, r, q.
Dla niezerowej materii na linii +q zgodność z OneFlow wymaga gY = 0.
Dowód dotyczy oryginalnego operatora JR i korzysta z jego inwolucji osiowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}
variable {m r gY q : ℝ} {D : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem plus_chiral_obstruction (hu : normSq u = 1) (hg : gY ≠ 0)
    (h : embeddedJRMaxwell u m r gY q (fun t => join u 0 (D t)) A E)
    (hd : DiracMaxwellDynamics m r q D A E) : D = 0 := by
  have hp := ((jrEvolution_iff hu m r gY q A (fun _ => 0) D).mp h.1).2
  have h₀ := (embedded_single_iff hu m r q A E D).mpr hd
  have hp₀ := ((jrEvolution_iff hu m r 0 q A (fun _ => 0) D).mp h₀.1).2
  funext t
  have ha : axialField (D t) = 0 := by
    funext x
    have hh := (SpinDeriv.iff_vector.mp (hp t x)).unique (SpinDeriv.iff_vector.mp (hp₀ t x))
    rw [smul_right_inj (neg_ne_zero.mpr Complex.I_ne_zero), neg_zero, chiralDW_zero,
      chiralDW, add_eq_left, smul_eq_zero_iff_right
        (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hg))] at hh
    exact hh
  rw [← axialField_sq (D t), ha]
  funext x
  simp [axialField, axial]

theorem plus_chiral_iff (hu : normSq u = 1) (hd : DiracMaxwellDynamics m r q D A E) :
    hamiltonPath (coverEnergy u m r gY q) (fun t => join u 0 (D t)) A E ↔
      gY = 0 ∨ D = 0 := by
  rw [hamilton_cover_iff hu]
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun hg => plus_chiral_obstruction hu hg h hd
  · rintro (rfl | rfl)
    · exact (embedded_single_iff hu m r q A E D).mpr hd
    · have h₀ := (embedded_single_iff hu m r q A E 0).mpr hd
      refine ⟨?_,h₀.2⟩
      intro t x
      have hh := h₀.1 t x
      simp only [Pi.zero_apply, jrDiracH_join hu, chiralDW_zero_input] at hh ⊢
      exact hh

theorem oneFlow_chiral_iff (hu : normSq u = 1) {s : ℝ → State n} {b : Sites n → ℝ}
    {s₀ : State n} (hs : oneFlowFields m r q b s₀ s) (hD : s₀.1 ≠ 0) :
    hamiltonPath (coverEnergy u m r gY q)
      (fun t => join u 0 (s t).1) (fun t => (s t).2.1) (fun t => (s t).2.2) ↔
      gY = 0 := by
  rw [plus_chiral_iff hu hs.2.1]
  refine or_iff_left ?_
  intro h
  have hh := congrFun h 0
  rw [hs.1] at hh
  exact hD hh

end SeedCore.V5.B1Restrict

import SeedCore.V5.LiePotential.LieAAxisForces

/-!
# Kiedy pełne równania zachowują stały Higgs i oś?

Równoważność dotyczy pełnego pola wektorowego. Kierunek konieczny
odzyskuje równania Maxwella z projekcji pochodnych w przestrzeni
liniowej. Dopuszczamy q = 0 i dowolnie duże potencjały.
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
open SeedCore.V5.B1Restrict (currentAligned scalarBalanced linkDeriv_vector isoDeriv_vector)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- Równania w fizycznej konwencji znaków przy pięciu niezależnych polach. -/
theorem equations_iff (c : Couplings) (q : ℝ) (A : ℝ → Potential n) (Φ : ℝ → Scalar n)
    (Ψ : ℝ → DoubletField n) (E : ℝ → Electric n) (P : ℝ → Scalar n) :
    Dynamics c q (fun t => state (A t) (Φ t) (Ψ t) (E t) (P t)) ↔
      jrEvolution c.m c.r c.gY (fun t => links q (A t)) (fun t => asMatrices (Φ t)) Ψ ∧
      ∀ t, HasDerivAt A (-E t) t ∧ HasDerivAt Φ (P t) t ∧
        HasDerivAt E (electricRate c q ((A t, Φ t), Ψ t)) t ∧
        HasDerivAt P (momentumRate c q ((A t, Φ t), Ψ t)).2 t := by
  constructor
  · intro h
    refine ⟨h.jr, fun t => ?_⟩
    obtain ⟨hw,hp⟩ := (derivative_prod_iff _ _ _).mp (h t)
    obtain ⟨hA,hΦ⟩ := (derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hw).1
    obtain ⟨hE,hP⟩ := (derivative_prod_iff _ _ _).mp hp
    refine ⟨hA,hΦ,?_,hP⟩
    have hn : HasDerivAt (-E) (momentumRate c q ((A t, Φ t), Ψ t)).1 t := hE
    have hp' := hn.neg
    rw [neg_neg] at hp'
    exact hp'
  · rintro ⟨hψ,h⟩ t
    obtain ⟨ha,hφ,he,hp⟩ := h t
    have hs : HasDerivAt Ψ (spinRate c q ((A t, Φ t), Ψ t)) t :=
      isoDeriv_vector.mp (hψ t)
    have hE : HasDerivAt (-E) (momentumRate c q ((A t, Φ t), Ψ t)).1 t := by
      exact he.neg.congr_deriv (neg_neg _)
    exact ((ha.prodMk hφ).prodMk hs).prodMk (hE.prodMk hp)

omit [∀ a, NeZero (n a)] in
theorem paint_rate_iff (hu : normSq u = 1) {A : ℝ → LinkArray n} {V : Electric n} {t : ℝ} :
    HasDerivAt (fun s => paint u (A s)) V t ↔
      HasDerivAt A (component (seedField u) V) t ∧
        V = paint u (component (seedField u) V) := by
  have he (B : LinkArray n) : component (seedField u) (paint u B) = B := component_seed hu B
  constructor
  · intro h
    have hd := component_rate u h
    simp only [he] at hd
    exact ⟨hd, h.unique (paint_rate u hd)⟩
  · rintro ⟨h,hV⟩
    exact (paint_rate u h).congr_deriv hV.symm

omit [∀ a, NeZero (n a)] in
theorem axis_velocity_iff (hu : normSq u = 1) {A : ℝ → LinkArray n} {E : LinkArray n} {t : ℝ} :
    HasDerivAt (fun s => paint u (A s)) (-paint u E) t ↔ HasDerivAt A (-E) t := by
  have he : component (seedField u) (paint u (-E)) = -E := component_seed hu _
  rw [← paint_neg, paint_rate_iff hu, he, and_iff_left rfl]

theorem axis_electric_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) {E : ℝ → LinkArray n} {t : ℝ} :
    HasDerivAt (fun s => paint u (E s)) (electricRate c q (axisConfig u Ψ A)) t ↔
      HasDerivAt E (maxwellRate u c.r q Ψ A) t ∧ PulledAligned u c.r q Ψ A := by
  rw [paint_rate_iff hu, electric_projection hu, electric_axis_iff hu]

theorem axis_higgs_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : DoubletField n) (A : LinkArray n) (t : ℝ) :
    HasDerivAt (fun _ => (0 : Scalar n)) (momentumRate c q (axisConfig u Ψ A)).2 t ↔
      scalarBalanced u c.lam c.v c.gY Ψ := by
  rw [← higgs_axis_iff hu c q Ψ A]
  exact ⟨fun h => h.unique (hasDerivAt_const _ _),
    fun h => (hasDerivAt_const _ _).congr_deriv h.symm⟩

/-- Kryterium ścisłe. Składowa poprzeczna prądu ma zniknąć na obrazie
różniczki wykładnika. Nie żądamy odwracalności tej różniczki. -/
theorem dynamics_axis_iff (hu : normSq u = 1) (c : Couplings) (q : ℝ)
    (Ψ : ℝ → DoubletField n) (A E : ℝ → LinkArray n) :
    Dynamics c q (fun t => axisState u (Ψ t) (A t) (E t)) ↔
      embeddedJRMaxwell u c.m c.r c.gY q Ψ A E ∧
      (∀ t, PulledAligned u c.r q (Ψ t) (A t)) ∧
      (∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t)) := by
  unfold axisState
  rw [equations_iff]
  simp only [links_paint hu]
  constructor
  · rintro ⟨hψ,h⟩
    have he (t : ℝ) := (axis_electric_iff hu c q (Ψ t) (A t)).mp (h t).2.2.1
    exact ⟨⟨hψ, fun t => linkDeriv_vector.mpr ((axis_velocity_iff hu).mp (h t).1),
      fun t => linkDeriv_vector.mpr (he t).1⟩, fun t => (he t).2,
      fun t => (axis_higgs_iff hu c q (Ψ t) (A t) t).mp (h t).2.2.2⟩
  · rintro ⟨hd,hj,hs⟩
    exact ⟨hd.1, fun t =>
      ⟨(axis_velocity_iff hu).mpr (linkDeriv_vector.mp (hd.2.1 t)),
        hasDerivAt_const _ _, (axis_electric_iff hu c q (Ψ t) (A t)).mpr
          ⟨linkDeriv_vector.mp (hd.2.2 t), hj t⟩,
        (axis_higgs_iff hu c q (Ψ t) (A t) t).mpr (hs t)⟩⟩

theorem lift_maxwell (hu : normSq u = 1) {c : Couplings} {q : ℝ}
    {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}
    (hd : embeddedJRMaxwell u c.m c.r c.gY q Ψ A E)
    (hj : ∀ t, currentAligned u c.r (embed u q (A t)) (Ψ t))
    (hs : ∀ t, scalarBalanced u c.lam c.v c.gY (Ψ t)) :
    Dynamics c q (fun t => axisState u (Ψ t) (A t) (E t)) :=
  (dynamics_axis_iff hu c q Ψ A E).mpr ⟨hd, fun t => pulled_of_aligned hu (hj t), hs⟩

end SeedCore.V5.LieA

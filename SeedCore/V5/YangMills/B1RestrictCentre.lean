import SeedCore.V5.YangMills.B1RestrictCut
import SeedCore.V5.YangMills.B1RestrictLift

/-!
# Nieredukowalne rozwiązanie pełnych równań Wilsona

Plakietka w niejednostkowym elemencie centrum SU(2) może być stacjonarna.
Dla konkretnej konfiguracji wszystkie siły, pędy, materia i reszta Gaussa
są zerowe. Nie istnieje żaden reprezentant rzeczywisty dający trajektorię L5.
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


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

/-- Iloraz obrotów zachowuje sinus także przy niezależnych zmianach
reprezentantów na różnych krawędziach. -/
theorem sineFlux_descends (hu : normSq u = 1) {A B : LinkArray n}
    (h : embed u q A = embed u q B) : sineFlux q A = sineFlux q B := by
  funext a b x
  have he := congrArg (fun U => plaquette U a b x) h
  simp only [plaquette_embed hu] at he
  have hθ := (hopf_eq_iff_mod hu _ _).mp he
  rw [← Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hθ
  have hs : Real.sin (q * flux A a b x) = Real.sin (q * flux B a b x) :=
    congrArg Real.Angle.sin hθ
  rw [sineFlux, sineFlux, wilsonSlope, wilsonSlope, hs]

theorem wilsonMagnetic_descends (hu : normSq u = 1) {A B : LinkArray n}
    (h : embed u q A = embed u q B) : wilsonMagnetic q A = wilsonMagnetic q B :=
  congrArg coDiv (sineFlux_descends hu h)

theorem centre_magnetic_zero (hu : normSq u = 1) {T : LinkArray n}
    (h : embed u q T = embed u q (-T)) : wilsonMagnetic q T = 0 := by
  have hz : sineFlux q T = 0 := by
    funext a b x
    have hh := congrFun (congrFun (congrFun (sineFlux_descends hu h) a) b) x
    simp only [sineFlux, wilsonSlope, flux_neg, Pi.neg_apply, mul_neg, Real.sin_neg, neg_div] at hh
    simp only [sineFlux, wilsonSlope, Pi.zero_apply]
    linarith
  simp [wilsonMagnetic, hz, coDiv, diff, funext_iff]

theorem vacuum_dirac_zero (hu : normSq u = 1) (m r gY q : ℝ) (B : LinkArray n) :
    jrDiracH m r gY (embed u q B) (constantHiggs u) 0 = 0 := by
  have hz : join (n := n) u 0 0 = 0 := by
    funext x i
    simp [join, mix_as_iso, actSpinor_apply]
  have h := jrDiracH_join hu m r gY q B 0 0
  rw [chiralDW_zero_input, chiralDW_zero_input, hz] at h
  exact h

theorem vacuum_current (r : ℝ) (U : NonAbelianLinks n 2) (K : Mat2) :
    jrCurrent K r U 0 = 0 := by
  funext a x
  simp [jrCurrent_eval, jrBond, jrInner, diracInner, pairInner]

theorem vacuum_charge_current (hu : normSq u = 1) (r q : ℝ) (U : NonAbelianLinks n 2) :
    jrChargeCurrent u r q U 0 = 0 := by
  rw [jrCharge_eq_axis hu, vacuum_current, smul_zero]

theorem wilson_vacuum_iff (hu : normSq u = 1) (hq : q ≠ 0) (lam m r gY : ℝ)
    (B : LinkArray n) :
    axisCanonical u lam 1 m r gY q 0 (fun _ => B) 0 ↔ wilsonMagnetic q B = 0 := by
  rw [axisCanonical_iff hu hq continuous_const, hamilton_wilson_iff hu hq]
  constructor
  · intro h
    funext a x
    have hh := h.1.2.2 0 a x
    simp only [Pi.zero_apply, vacuum_charge_current hu, sub_zero] at hh
    exact hh.unique (hasDerivAt_const _ _)
  · intro h
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro t x
      change IsoDeriv (fun _ => 0) ((-Complex.I) •
        jrDiracH m r gY (embed u q B) (constantHiggs u) 0 x) t
      rw [vacuum_dirac_zero hu, Pi.zero_apply, smul_zero]
      exact fun _ => SpinDeriv.iff_vector.mpr (hasDerivAt_const _ _)
    · intro t a x
      simp only [Pi.zero_apply, neg_zero]
      exact hasDerivAt_const _ _
    · intro t a x
      simp only [h, Pi.zero_apply, vacuum_charge_current hu, sub_zero]
      exact hasDerivAt_const _ _
    · intro t a x K _
      simp [vacuum_current]
    · intro t x K _
      simp [scalarResidual, axialSource, jrInner, diracInner, pairInner]

/-- Żadne ciągłe lub nieciągłe przestawienie reprezentantów w rozwiązaniu
nie usunie plakietki −1. Wystarcza nawet wymóg zgodności U w chwili 0. -/
theorem centre_no_lift (hu : normSq u = 1) {T : LinkArray n} {a b : Fin 3} {x : Sites n}
    (hc : q * flux T a b x = Real.pi) (m r gY : ℝ) :
    ¬∃ A : ℝ → LinkArray n, embed u q (A 0) = embed u q T ∧
      embeddedJRMaxwell u m r gY q 0 A 0 := by
  rintro ⟨A,he,hd⟩
  have hm : magnetic (A 0) = 0 := by
    funext i y
    have hh := hd.2.2 0 i y
    simp only [Pi.zero_apply, vacuum_charge_current hu, sub_zero] at hh
    exact hh.unique (hasDerivAt_const _ _)
  have hf := (magnetic_eq_zero_iff _).mp hm
  have hw := congrArg (fun U => wilsonPlaquetteAction U a b x) he
  simp only [wilsonAction_embed hu, abelian_wilsonAction_eq_one_sub_cos, hf, Pi.zero_apply,
    hc, mul_zero, Real.cos_pi, Real.cos_zero] at hw
  norm_num at hw

/-- Przykład w kierunku od pełnego układu ku L5. Obejmuje dowolne m,r,gY,
dowolną stałą λ i każde niezerowe q, przy v = 1. -/
theorem centre_counterexample (hu : normSq u = 1) (hq : q ≠ 0)
    {b : Fin 3} (hb : 1 < n b) (lam m r gY : ℝ) :
    ∃ T : LinkArray n, (∃ i, plaquette (embed u q T) i b 0 = -1) ∧
      axisCanonical u lam 1 m r gY q 0 (fun _ => T) 0 ∧
      gaussLaw q 0 (embed u q T) 0 (constantHiggs u) 0 0 ∧
      ¬∃ A : ℝ → LinkArray n, embed u q (A 0) = embed u q T ∧
        embeddedJRMaxwell u m r gY q 0 A 0 := by
  obtain ⟨T,_,⟨i,hi⟩,he,_,_⟩ := cut_lifts hu hq hb
  have ht : embed u q T = embed u q (-T) := by simpa using he 0
  refine ⟨T,⟨i,?_⟩,(wilson_vacuum_iff hu hq lam m r gY T).mpr (centre_magnetic_zero hu ht),
    ?_,centre_no_lift hu hi m r gY⟩
  · rw [plaquette_embed hu, hi]
    simp [hopfRot]
  · intro x K _
    simp [colourDivergence, colourPair, colourDensity, jrInner, diracInner, pairInner]

end SeedCore.V5.B1Restrict

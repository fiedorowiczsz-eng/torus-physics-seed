import SeedCore.V5.Witness.PairNFailure
import SeedCore.V5.Witness.PairNWound

/-!
# Niewidoczny numer nawinięcia i niezgodność na orbicie cechowania

Wszystkie nawinięcia dają dokładnie ten sam pełny stan początkowy
teorii zwartej. Obie zwarte siły magnetyczne znikają na całej kracie.
Niezgodność z Maxwellem jest wykrywalna przez znak śladu jednej
plakietki. Utrzymuje się także po dowolnym lokalnym cechowaniu SU(2)
i zmianie osi zanurzenia w otoczeniu chwili początkowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L3_LatticeNonAbelian
open SeedCore.V5 SeedCore.V5.B1Restrict
open SeedCore.V5.B1YM (Couplings Phase Physical number Gauge gauge)
open SeedCore.V5.B1Bridge (axisState axisPath axis_physical G)
open Filter
open scoped Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u w : SeedPair} {q p : ℝ} {k : ℕ}

theorem wound_same_links (hu : normSq u = 1) (hq : q ≠ 0) (k l : ℕ) :
    embed u q (wound (n := n) q k) = embed u q (wound q l) := by
  apply (embed_eq_iff_mod hu _ _ _).mpr
  intro i x
  by_cases hx : i = 2 ∧ x 0 = 0
  · refine ⟨(k : ℤ) - l,?_⟩
    simp only [wound, sheet, ite_eq_left hx, mul_sub, mul_div_cancel₀ _ hq, angle,
      Int.cast_sub, Int.cast_natCast]
    ring
  · exact ⟨0,by simp [wound, sheet, hx]⟩

theorem wound_sine (hq : q ≠ 0) (k : ℕ) (i j : Fin 3) (x : Sites n) :
    Real.sin (q * flux (wound q k) i j x) = 0 := by
  have hh (a : Fin 3) (y : Sites n) : Real.sin (q * wound q k a y) = 0 := by
    unfold wound sheet
    split
    · rw [mul_div_cancel₀ _ hq, angle, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    · rw [mul_zero,Real.sin_zero]
  simp only [flux, mul_sub, mul_add, Real.sin_sub, Real.sin_add, hh, zero_mul,
    mul_zero, sub_zero, add_zero]

theorem wound_forces (hq : q ≠ 0) (hn : 1 < n 0) (k : ℕ) :
    wilsonMagnetic q (wound (n := n) q k) = 0 ∧ capMagnetic q (wound (n := n) q k) = 0 ∧
    q * magnetic (wound (n := n) q k) 2 0 = 2 * angle k := by
  refine ⟨?_,?_,?_⟩
  · funext i x
    simp [wilsonMagnetic, coDiv, diff, sineFlux, wilsonSlope, wound_sine hq]
  · funext i x
    simp [capMagnetic, coDiv, diff, capFaces, capSlope, wound_sine hq]
  · rw [wound, sheet_magnetic]
    simp [sheet, before, after, one_ne_origin hn]
    rw [mul_left_comm, mul_div_cancel₀ _ hq]

theorem gauge_mismatch (hu : normSq u = 1) (hw : normSq w = 1) (hp : p ≠ 0)
    {A B : LinkArray n} (hc : Real.cos (q * flux A 2 0 0) < 0) (g : Gauge n)
    (he : embed w p B = nonAbelianGaugeTransform g.val (embed u q A)) : Mismatch w p B := by
  apply mismatch hw hp
  intro hh
  have hz := congrArg (fun U => wilsonPlaquetteAction U 2 0 0) he
  simp only [wilsonPlaquetteAction_gauge_invariant g.val g.unitary,
    wilsonAction_embed hu, wilsonAction_embed hw, abelian_wilsonAction_eq_one_sub_cos] at hz
  linarith [half_cos (hh 2 0 0)]

theorem gauge_obstruction_near_zero (hu : normSq u = 1) (hq : q ≠ 0) (hn : 1 < n 0)
    {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}
    (h : Solution u q (wound q k) P D A E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (w : SeedPair) (p : ℝ) (g : Gauge n) (B : LinkArray n),
      normSq w = 1 → p ≠ 0 →
      embed w p B = nonAbelianGaugeTransform g.val (embed u q (A t)) → Mismatch w p B := by
  have hc : Real.cos (q * flux (A 0) 2 0 0) < 0 := by
    rw [h.initA, wound_angle hq hn, angle_cos]
    norm_num
  have ht : ContinuousAt (fun t => Real.cos (q * flux (A t) 2 0 0)) 0 :=
    Real.continuous_cos.continuousAt.comp ((flux_rate h.l5 0 2 0 0).continuousAt.const_mul q)
  filter_upwards [ht.tendsto.eventually (gt_mem_nhds hc)] with t hs
  exact fun _ _ g _ hw hp => gauge_mismatch hu hw hp hs g

end SeedCore.V5.PairN

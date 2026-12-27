import SeedCore.V5.YangMills.B1RestrictBianchi
import SeedCore.V5.YangMills.B1RestrictCompact
import SeedCore.V5.YangMills.B1RestrictFlatLift
import SeedCore.V5.YangMills.B1RestrictProjection
import SeedCore.V5.YangMills.B1RestrictPrincipal

/-!
# Od zwartych łączy do wybranego rzeczywistego strumienia

Warunki modulo pełny obrót, lokalny Bianchi oraz warunek globalny na
średnie wystarczą do podniesienia. Holonomie łączy wokół torusa
odtwarzamy osobno jako płaską rzeczywistą poprawkę do potencjału.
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


variable {n : Fin 3 → ℕ} {u : SeedPair} {q : ℝ}

theorem axisAngle_all (hu : normSq u = 1) (θ : ℝ) :
    axisAngle u (hopfRot θ u) = (θ : Real.Angle).toReal := by
  have he : hopfRot θ u = hopfRot (θ : Real.Angle).toReal u := by
    rw [hopf_eq_iff_mod hu, ← Real.Angle.angle_eq_iff_two_pi_dvd_sub, Real.Angle.coe_toReal]
  rw [he]
  exact axisAngle_hopf hu (Real.Angle.toReal_mem_Ioc _)

variable [∀ a, NeZero (n a)] {U : NonAbelianLinks n 2}

theorem congruent_flux_flat (hu : normSq u = 1) {A C : LinkArray n}
    (h : ∀ i j x, plaquette (embed u q A) i j x = hopfRot (q * flux C i j x) u) :
    compactFlat (embed u q (A - C)) := by
  intro i j x
  have he := h i j x
  rw [plaquette_embed hu, hopf_eq_iff_mod hu] at he
  rw [plaquette_embed hu, flux_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, mul_sub]
  have hz : hopfRot 0 u = 1 := by simp [hopfRot]
  rw [← hz, hopf_eq_iff_mod hu, sub_zero]
  exact he

theorem prescribed_flux_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hU : ∀ i x, IsSU2Mat (U i x) ∧ U i x * blochHiggs u * (U i x)ᴴ = blochHiggs u)
    (F : Faces n) :
    (∃ B : LinkArray n, embed u q B = U ∧ flux B = F) ↔
      (∀ i j x, plaquette U i j x = hopfRot (q * F i j x) u) ∧ closedFaces F ∧ zeroMeans F := by
  constructor
  · rintro ⟨B,rfl,rfl⟩
    exact ⟨fun i j x => plaquette_embed hu q B i j x,flux_closed B,flux_zeroMeans B⟩
  · rintro ⟨hp,hc,hm⟩
    obtain ⟨A,hA⟩ := embed_surjective hu hq U hU
    obtain ⟨C,hC⟩ := (flux_range_iff F).mpr ⟨hc,hm⟩
    have hf : compactFlat (embed u q (A - C)) :=
      congruent_flux_flat hu (by rw [hA, hC]; exact hp)
    obtain ⟨B,hB,hBf⟩ :=
      (flat_representative_iff hu hq (embed_stabilizes hu q (A - C))).mpr hf
    refine ⟨A - ((A - C) - B), (embed_translate hu hB.symm A).trans hA,?_⟩
    rw [flux_sub, flux_sub, flux_sub, hBf, sub_zero, sub_sub_cancel, hC]

/-- Warunek dziedziny zdefiniowany na samych plakietkach. -/
def awayFromCut (u : SeedPair) (U : NonAbelianLinks n 2) : Prop :=
  ∀ i j x, |axisAngle u (plaquette U i j x)| < Real.pi

theorem chartFlux_reconstructs (hu : normSq u = 1) (hq : q ≠ 0)
    (hU : ∀ i x, IsSU2Mat (U i x) ∧ U i x * blochHiggs u * (U i x)ᴴ = blochHiggs u)
    (i j : Fin 3) (x : Sites n) :
    plaquette U i j x = hopfRot (q * chartFlux u q U i j x) u := by
  obtain ⟨A,rfl⟩ := embed_surjective hu hq U hU
  rw [chartFlux, plaquette_embed hu, axisAngle_all hu, mul_div_cancel₀ _ hq,
    hopf_eq_iff_mod hu, ← Real.Angle.angle_eq_iff_two_pi_dvd_sub, Real.Angle.coe_toReal]

/-- Brak cięcia na każdej plakietce nie wystarcza do globalnego
rzeczywistego podniesienia w otwartej gałęzi. -/
theorem open_representative_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (hU : ∀ i x, IsSU2Mat (U i x) ∧ U i x * blochHiggs u * (U i x)ᴴ = blochHiggs u) :
    (∃ B : LinkArray n, embed u q B = U ∧ openBranch q B) ↔
      awayFromCut u U ∧ closedFaces (chartFlux u q U) ∧ zeroMeans (chartFlux u q U) := by
  constructor
  · rintro ⟨B,rfl,hB⟩
    rw [chartFlux_embed hu hq B hB]
    refine ⟨?_,flux_closed B,flux_zeroMeans B⟩
    intro i j x
    have ha := abs_lt.mp (hB i j x)
    rw [plaquette_embed hu, axisAngle_hopf hu ⟨ha.1,ha.2.le⟩]
    exact hB i j x
  · rintro ⟨ha,hc,hm⟩
    obtain ⟨B,hB,hF⟩ := (prescribed_flux_iff hu hq hU (chartFlux u q U)).mpr
      ⟨chartFlux_reconstructs hu hq hU,hc,hm⟩
    refine ⟨B,hB,fun i j x => ?_⟩
    rw [hF,chartFlux, mul_div_cancel₀ _ hq]
    exact ha i j x

end SeedCore.V5.B1Restrict

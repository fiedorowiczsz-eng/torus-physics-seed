import SeedCore.V5.Charge.UniRankMagnetic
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Recovery

open SeedCore.V5.Product SeedCore.V5.ChargeC
open SeedCore.L5_DiracMaxwellTwoSpecies
open Real (pi)
open Filter hiding pi join
open Topology

open SeedCore.V5.RadialU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ j, NeZero (n j)]
  {q : ℝ} {c : Couplings}

def admissibleSizes (L : FacesAt n) (c : Couplings) (b : Mode) (q : ℝ) : Set ℕ :=
  {k | ∃ (I : Type) (inst : Fintype I) (d : Model I),
    letI := inst
    d.c = c ∧ d.mode = b ∧ k = Fintype.card I ∧
    ∀ B : Finset ℝ, 0 ∈ B → B.card ≤ 2*k+3 → ∃ Φ F, MagneticTest L d q Φ F B}

/-- Lower bound using only the number, both initial constraints and a
single time-dependent flux reading per trial. Even the local encoder and
the initial Higgs may be chosen anew for each finite set of probe values.
Upper bound from one fixed encoder with exact global evolution. -/
theorem magnetic_minimum (L : FacesAt n) (b : Mode) (hq : q ≠ 0) (hy : c.gY = 0)
    (hv : vacuum c) : IsLeast (admissibleSizes L c b q) 4 := by
  constructor
  · exact ⟨Four,inferInstance,quartet c b q,rfl,rfl,by simp [Four],
      fun B _ _ => ⟨_,_,quartet_test L b q hy hv B⟩⟩
  · rintro k ⟨I,inst,d,_,_,rfl,h⟩
    let _ := inst
    obtain ⟨B,h₀,hB,he⟩ := four_from_faces L d hq
    obtain ⟨Φ,F,hF⟩ := h B h₀ hB
    exact (he Φ F hF).2.1

def Prepared (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι) : Prop :=
  ∀ P D E, twoSpeciesGauss q D P E = 0 →
    Law d (dataWorld F Φ P D 0 E) ∧ particles d (dataWorld F Φ P D 0 E) = pairNumber P D

theorem concrete_failure (L : FacesAt n) (d : Model ι) (hq : q ≠ 0)
    (hk : Fintype.card ι < 4) :
    ∃ B : Finset ℝ, 0 ∈ B ∧ B.card ≤ 9 ∧ ∀ Φ F, Prepared d q Φ F →
      ∃ (P D : DiracField n) (E : LinkArray n), twoSpeciesGauss q D P E = 0 ∧
      ∃ a x, ∃ v ∈ B, ¬ OneFace L d q Φ F P D E a x v := by
  obtain ⟨B,h₀,hB,h⟩ := four_from_faces L d hq
  refine ⟨B,h₀,by omega,?_⟩
  intro Φ F hp
  by_contra! h'
  exact (not_le_of_gt hk) (h Φ F ⟨hp,h'⟩).2.1

end SeedCore.V5.Recovery

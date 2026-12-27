import SeedCore.V5.YangMills.B1RestrictSharp
import SeedCore.V5.YangMills.B1RestrictFrozen
import SeedCore.V5.YangMills.B1RestrictReconstruction

/-!
# Redukcja z danych zwartych dla energii głównego kąta

Przy ustalonej reprezentacji startowej warunek na realne strumienie
sprawdzamy w jednej chwili. Przy braku początkowego reprezentanta
stosujemy trzy testy geometryczne wyłącznie do macierzy plakietek.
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
variable {lam v m r gY q : ℝ} {Ψ : ℝ → DoubletField n}
variable {U F : ℝ → NonAbelianLinks n 2} {PiH : ℝ → Sites n → Mat2}
variable {W : GaugeAction n} {B : LinkArray n}

theorem frozen_lift_path (hu : normSq u = 1) (hq : q ≠ 0)
    (h : CanonicalFor W lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) (hB : embed u q B = U 0) :
    ∃! P : ℝ → LinkArray n, P 0 = B ∧ Continuous P ∧ (∀ t, embed u q (P t) = U t) ∧
      onAxis W u lam v m r gY q Ψ P (fun t => axisField u (F t)) := by
  let Z := fun t => axisField u (F t)
  let P := liftedPotential B Z
  have hn := frozen_normal_form hu hq h hU
  have hc : Continuous Z := canonical_E_continuous hu hn
  have hp : P 0 = B := liftedPotential_start _ _
  have hp' : Continuous P := liftedPotential_continuous _ hc
  have he : ∀ t, embed u q (P t) = U t := embed_follows_motion hu
    (U := U) (E := Z) hn.linkVelocity ((congrArg (embed u q) hp).trans hB)
    (liftedPotential_rate _ hc)
  refine ⟨P,⟨hp,hp',he,?_⟩,?_⟩
  · unfold onAxis
    rw [funext he]
    exact hn
  · rintro Q ⟨hQ,hcQ,heQ,_⟩
    exact continuous_lift_unique hu hq hcQ hp' (hQ.trans hp.symm)
      (fun t => (heQ t).trans (he t).symm)

theorem principal_fixed_start_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : CanonicalFor (principalEnergy q) lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) (hB : embed u q B = U 0) :
    (∃! P : ℝ → LinkArray n, P 0 = B ∧ (∀ t, embed u q (P t) = U t) ∧
      embeddedJRMaxwell u m r gY q Ψ P (fun t => axisField u (F t))) ↔
      openBranch q B := by
  obtain ⟨P,⟨hp,hc,he,ha⟩,_⟩ := frozen_lift_path hu hq h hU hB
  have identity (Q : ℝ → LinkArray n) (hQ : Q 0 = B) (heQ : ∀ t, embed u q (Q t) = U t)
      (hd : embeddedJRMaxwell u m r gY q Ψ Q (fun t => axisField u (F t))) : Q = P := by
    have hcQ : Continuous Q := continuous_pi fun a => continuous_pi fun x =>
      continuous_iff_continuousAt.mpr fun t => (hd.2.1 t a x).continuousAt
    exact continuous_lift_unique hu hq hcQ hc (hQ.trans hp.symm)
      (fun t => (heQ t).trans (he t).symm)
  rw [← hp, ← principal_reduce_iff hu hq hc ha]
  constructor
  · rintro ⟨Q,⟨hq₀,hQ,hd⟩,_⟩
    rw [← identity Q (hq₀.trans hp) hQ hd]
    exact hd
  · intro hd
    exact ⟨P,⟨rfl,he,hd⟩,fun Q hQ => identity Q (hQ.1.trans hp) hQ.2.1 hQ.2.2⟩

theorem principal_reduction_iff (hu : normSq u = 1) (hq : q ≠ 0)
    (h : CanonicalFor (principalEnergy q) lam v m r gY q U F (fun _ => constantHiggs u) PiH Ψ)
    (hU : inStabilizer u U) :
    (∃ P : ℝ → LinkArray n, (∀ t, embed u q (P t) = U t) ∧
      embeddedJRMaxwell u m r gY q Ψ P (fun t => axisField u (F t))) ↔
      awayFromCut u (U 0) ∧ closedFaces (chartFlux u q (U 0)) ∧ zeroMeans (chartFlux u q (U 0)) := by
  rw [← open_representative_iff hu hq (fun a x => ⟨h.group 0 a x,hU 0 a x⟩)]
  constructor
  · rintro ⟨P,he,hd⟩
    have ha : principalCanonical u lam v m r gY q Ψ P (fun s => axisField u (F s)) := by
      unfold principalCanonical onAxis
      rw [funext he]
      exact frozen_normal_form hu hq h hU
    exact ⟨P 0,he 0,((principal_lift_iff hu hq hd).mp ha).1 0⟩
  · rintro ⟨C,hC,ho⟩
    obtain ⟨P,⟨_,he,hd⟩,_⟩ := (principal_fixed_start_iff hu hq h hU hC).mpr ho
    exact ⟨P,he,hd⟩

end SeedCore.V5.B1Restrict

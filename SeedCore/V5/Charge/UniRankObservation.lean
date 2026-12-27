import SeedCore.V5.Charge.UniRankCoefficients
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ j, NeZero (n j)]
  {d : Model ι} {q : ℝ} {Φ : Scalar n} {F : SiteEncoding n ι}

/-- The probe reads a single face adjacent to the prepared link.
Validity excludes the degenerate face in which the two occurrences
of that link would cancel. -/
structure FacesAt (n : Fin 3 → ℕ) [∀ j, NeZero (n j)] where
  direction : Fin 3 → Sites n → Fin 3
  transverse : ∀ a x, direction a x ≠ a
  separated : ∀ a x, after (direction a x) x ≠ x

def OneFace (L : FacesAt n) (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι)
    (P D : DiracField n) (E : LinkArray n) (a : Fin 3) (x : Sites n) (v : ℝ) : Prop :=
  ∃ (z : ℝ → World n ι) (w : ℝ → State2 n),
    z 0 = dataWorld F Φ P D (scan a x v) E ∧
    w 0 = ((D,P),scan a x v,E) ∧ Motion d z ∧ MaxwellPath d.c q w ∧
    Returns (fun t => flux (z t).1.2.1 a (L.direction a x) x - flux (w t).2.1 a (L.direction a x) x)

structure MagneticTest (L : FacesAt n) (d : Model ι) (q : ℝ) (Φ : Scalar n)
    (F : SiteEncoding n ι) (B : Finset ℝ) : Prop where
  init : ∀ P D E, twoSpeciesGauss q D P E = 0 →
    Law d (dataWorld F Φ P D 0 E) ∧ particles d (dataWorld F Φ P D 0 E) = pairNumber P D
  fluxes : ∀ P D E, twoSpeciesGauss q D P E = 0 →
    ∀ a x, ∀ v ∈ B, OneFace L d q Φ F P D E a x v

variable {L : FacesAt n} {B : Finset ℝ}

theorem OneFace.curl {P D : DiracField n} {E : LinkArray n} {a : Fin 3} {x : Sites n}
    {v : ℝ} (h : OneFace L d q Φ F P D E a x v) :
    flux (error d q Φ F P D E (scan a x v)) a (L.direction a x) x = 0 := by
  obtain ⟨z,w,hz,hw,hm,hr,ht⟩ := h
  have he : Experiment d q z w := ⟨hm,hr,by rw [hz,hw]; rfl,by rw [hz,hw]; rfl⟩
  have hc := he.face a (L.direction a x) x ht
  rw [hz,hw] at hc
  exact hc

/-- No current, no phase law, no regularity of the local encoding, and
no premise concerning full trajectories beyond the selected face readings. -/
theorem MagneticTest.recover (h : MagneticTest L d q Φ F (insert 0 B))
    (hB : Samples d q B) : CurrentLift d q Φ F := by
  refine ⟨⟨fun P D E he => (h.init P D E he).2,?_⟩,fun P D E he => (h.init P D E he).1⟩
  intro P D E hg A
  apply sub_eq_zero.mp
  funext a x
  change error d q Φ F P D E A a x = 0
  rw [measured]
  apply hB
  intro t ht
  have he := h.fluxes P D E hg a x
  have h₀ := (he 0 (Finset.mem_insert_self _ _)).curl
  rw [scan_zero] at h₀
  have hi := isolate d q Φ F P D E a (L.direction a x) x (L.transverse a x) (L.separated a x) t
  rw [(he t (Finset.mem_insert_of_mem ht)).curl,h₀,sub_self] at hi
  exact sub_eq_zero.mp hi.symm

end SeedCore.V5.Recovery

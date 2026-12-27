import SeedCore.V5.Charge.UniRankObservation
import SeedCore.V5.Charge.ChargeCGlobalExact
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
  {q : ℝ} {c : Couplings} {b : Mode}

def place (n : Fin 3 → ℕ) : SiteEncoding n Four :=
  fun _ X i j => if j = i.2 then (if i.1 = 0 then X 0 else X 1) else 0

def baseHiggs (n : Fin 3 → ℕ) : Scalar n := radialField 1

omit [∀ j, NeZero (n j)] in
theorem place_data (P D : DiracField n) (A E : LinkArray n) :
    dataWorld (place n) (baseHiggs n) P D A E = storePair ((D,P),A,E) := by
  have he : radialField (0 : Sites n → ℝ) = 0 := by
    funext x
    simp [radialField]
  simp only [storePair,frozen,lock,he]
  rfl

theorem quartet_test (L : FacesAt n) (b : Mode) (q : ℝ) (hy : c.gY = 0) (hv : vacuum c)
    (B : Finset ℝ) : MagneticTest L (quartet c b q) q (baseHiggs n) (place n) B := by
  constructor
  · intro P D E hg
    rw [place_data]
    refine ⟨(Maxwell_law c b q _).mpr hg,?_⟩
    exact lock_particles c b q P D _ _ _ _
  · intro P D E _ a x v _
    obtain ⟨w,⟨hw,hm⟩,_⟩ :=
      twoSpecies_global_well_posed c.m c.r q D P (scan a x v) E
    have hc := Maxwell_certificate c b q hy hv (r := w)
      (w := ((D,P),scan a x v,E)) hw hm
    refine ⟨storePair ∘ w,w,?_,hw,hc.evolves,hm,?_⟩
    · rw [place_data]
      exact hc.start
    · have hA (t : ℝ) : ((storePair ∘ w) t).1.2.1 = (w t).2.1 := rfl
      simp only [hA,sub_self]
      exact Returns.zero

theorem four_from_faces (L : FacesAt n) (d : Model ι) (hq : q ≠ 0) :
    ∃ B : Finset ℝ, 0 ∈ B ∧ B.card ≤ 2*Fintype.card ι+3 ∧
      ∀ Φ F, MagneticTest L d q Φ F B →
        CurrentLift d q Φ F ∧ 4 ≤ Fintype.card ι ∧
        (∃ i j, i ≠ j ∧ d.Q i = -q ∧ d.Q j = -q) ∧
        (∃ k l, k ≠ l ∧ d.Q k = q ∧ d.Q l = q) := by
  obtain ⟨B,hB,h⟩ := finite_response d q
  refine ⟨insert 0 B,Finset.mem_insert_self _ _,?_,?_⟩
  · have hc := Finset.card_insert_le (0:ℝ) B
    omega
  · intro Φ F he
    have hv := he.recover h
    have hn := L.separated 0 0
    exact ⟨hv,hv.four_required hq hn,(current_lift_exact d hq hn Φ).mp ⟨F,hv⟩⟩

end SeedCore.V5.Recovery

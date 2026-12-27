import SeedCore.V5.Charge.UniRankObservation
import SeedCore.V5.Witness.PullGridPeriod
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

open SeedCore.V5.PullGrid

variable {n : Fin 3 → ℕ} [∀ j, NeZero (n j)]

theorem loop_iff (a : Fin 3) (x : Sites n) : after a x = x ↔ n a = 1 := by
  have he := advance_return a 1 x
  rw [show (1 : ℕ) = 0+1 by rfl,advance_succ,PullGrid.advance_zero] at he
  exact he.trans Nat.dvd_one

theorem faces_iff : Nonempty (FacesAt n) ↔
    ∃ a k, a ≠ k ∧ 1 < n a ∧ 1 < n k := by
  constructor
  · rintro ⟨L⟩
    have hh (a : Fin 3) : 1 < n (L.direction a 0) := by
      have h := mt (loop_iff _ _).mpr (L.separated a 0)
      have h₀ := NeZero.ne (n (L.direction a 0))
      omega
    exact ⟨_,_,L.transverse (L.direction 0 0) 0,hh _,hh _⟩
  · rintro ⟨a,k,hak,ha,hk⟩
    refine ⟨⟨fun i _ => if i = a then k else a,?_,?_⟩⟩
    · intro i x
      by_cases hi : i = a
      · simp [hi,hak.symm]
      · simp [hi,Ne.symm hi]
    · intro i x
      apply mt (loop_iff _ _).mp
      split
      · exact hk.ne'
      · exact ha.ne'

def boxFaces : FacesAt box :=
  (faces_iff (n := box) |>.mpr ⟨0,1,by decide,by decide,by decide⟩).some

end SeedCore.V5.Recovery

import SeedCore.V5.Charge.UniRankSamples
import SeedCore.V5.Charge.UniRankOscillation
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

variable {ι : Type} [Fintype ι]

def signalMap (q t : ℝ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := linkSignal q z t
  map_add' z v := by simp only [linkSignal,mul_add,Complex.add_re]
  map_smul' c z := by
    simp only [linkSignal,mul_smul_comm,Complex.smul_re,smul_eq_mul,RingHom.id_apply]
    ring

def response (d : Model ι) (q t : ℝ) : Amplitudes ι →ₗ[ℝ] ℝ where
  toFun w := (∑ i, d.weight * signalMap (d.Q i) t (w.1 i)) - signalMap q t w.2
  map_add' w u := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c w := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,
      mul_sub,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Fixed probes for a specified Hamiltonian. This is independent of
the lattice, the initial state, and the proposed encoding. -/
def Samples (d : Model ι) (q : ℝ) (B : Finset ℝ) : Prop :=
  ∀ w, (∀ t ∈ B, response d q t w = response d q 0 w) → ∀ t, response d q t w = 0

theorem finite_response (d : Model ι) (q : ℝ) :
    ∃ B : Finset ℝ, B.card ≤ 2*(Fintype.card ι+1) ∧ Samples d q B := by
  obtain ⟨B,hB,h⟩ := finite_samples (fun t => response d q t - response d q 0)
  rw [samples_card] at hB
  refine ⟨B,hB,?_⟩
  intro w hw t
  have he (u : ℝ) : response d q u w = response d q 0 w :=
    sub_eq_zero.mp (h w (fun x hx => sub_eq_zero.mpr (hw x hx)) u)
  have hg : Alternates (fun v => linkSignal q w.2 v) := by
    simpa only [one_mul] using signal_alternates q 1 w.2
  exact (he t).trans (sum_difference
    (fun i r => d.weight * linkSignal (d.Q i) (w.1 i) r) (fun v => linkSignal q w.2 v)
    (fun i => signal_alternates _ _ _) hg (response d q 0 w) he)

end SeedCore.V5.Recovery

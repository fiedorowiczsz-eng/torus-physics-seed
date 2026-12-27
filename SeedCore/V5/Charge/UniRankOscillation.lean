import SeedCore.V5.Charge.ChargeCLinkTest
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

def Alternates (f : ℝ → ℝ) : Prop := ∃ s, ∀ t, f (t+s) = -f t

theorem signal_alternates (q w : ℝ) (z : ℂ) :
    Alternates (fun t => w * linkSignal q z t) := by
  by_cases hq : q = 0
  · exact ⟨0,fun _ => by simp [linkSignal,hq]⟩
  have hp : ChargeC.phase q (pi/q) = -1 := by
    rw [ChargeC.phase,mul_div_cancel₀ _ hq,fourierPhase_eq,rot]
    simp
  refine ⟨pi/q,fun t => ?_⟩
  simp [linkSignal,(phase_character q).add,hp]
  ring

/-- Finite translation averages remove each oscillating term exactly.
No assumption of a common period on the possibly incommensurate charges. -/
theorem sum_flat {ι : Type} (I : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Alternates (f i))
    (v : ℝ) (h : ∀ t, ∑ i ∈ I, f i t = v) : v = 0 := by
  classical
  induction I using Finset.induction_on generalizing f v with
  | empty => simpa using (h 0).symm
  | @insert i I hi ih =>
    obtain ⟨s,hs⟩ := hf i
    let g (j : ι) (t : ℝ) := f j t + f j (t+s)
    have hg (j : ι) : Alternates (g j) := by
      obtain ⟨r,hr⟩ := hf j
      refine ⟨r,fun t => ?_⟩
      simp only [g,show t+r+s = t+s+r by ring,hr]
      ring
    have hh (t : ℝ) : ∑ j ∈ I, g j t = v + v := by
      have ha := h t
      have hb := h (t+s)
      rw [Finset.sum_insert hi] at ha hb
      rw [hs] at hb
      simp only [g,Finset.sum_add_distrib]
      linarith
    linarith [ih g hg _ hh]

theorem sum_difference {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ i, Alternates (f i)) (hg : Alternates g) (v : ℝ)
    (h : ∀ t, ∑ i, f i t - g t = v) : v = 0 := by
  obtain ⟨s,hs⟩ := hg
  let k (i : ι) (t : ℝ) := f i t + f i (t+s)
  have hk (i : ι) : Alternates (k i) := by
    obtain ⟨r,hr⟩ := hf i
    refine ⟨r,fun t => ?_⟩
    simp only [k,show t+r+s = t+s+r by ring,hr]
    ring
  have he (t : ℝ) : ∑ i, k i t = v+v := by
    simp only [k,Finset.sum_add_distrib]
    linarith [h t,h (t+s),hs t]
  linarith [sum_flat Finset.univ k hk _ he]

end SeedCore.V5.Recovery

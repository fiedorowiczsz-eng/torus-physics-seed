import SeedCore.V5.Unification.UniMaxwell
import SeedCore.V5.Sector.OnsetJet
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

open SeedCore.V5.Product
open SeedCore.L5_DiracMaxwellTwoSpecies
open Real (pi)
open Filter hiding pi join
open Topology

open SeedCore.V5.Onset

/-- At arbitrarily small nonzero times the absolute error divided by t²
is arbitrarily small. The selected times may depend on the observable. -/
def Returns (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ t in 𝓝[≠] (0 : ℝ), |f t / t^2| ≤ ε

theorem Returns.zero : Returns (fun _ => 0) := by
  intro ε hε
  exact Eventually.frequently (Eventually.of_forall fun _ => by simpa using hε.le)

theorem Returns.coefficient {f : ℝ → ℝ} {a : ℝ} (h : Returns f) (hj : Jet f 2 a) : a = 0 := by
  by_contra hn
  have hp := abs_pos.mpr hn
  have hf := h (|a|/2) (half_pos hp)
  unfold Jet at hj
  have he : |a| ≤ |a|/2 :=
    isClosed_Iic.mem_of_frequently_of_tendsto hf hj.abs
  linarith

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ j, NeZero (n j)]
  {d : Model ι} {q : ℝ}

def discrepancy (d : Model ι) (q : ℝ) (z : World n ι) (w : State2 n) : LinkArray n :=
  currentR d z.1 - q • twoSpeciesCurrent d.c.r q w.2.1 w.1.1 w.1.2

structure Experiment (d : Model ι) (q : ℝ) (z : ℝ → World n ι) (w : ℝ → State2 n) : Prop where
  full : Motion d z
  maxwell : MaxwellPath d.c q w
  potential : (z 0).1.2.1 = (w 0).2.1
  electric : (z 0).2.2 = (w 0).2.2

variable {z : ℝ → World n ι} {w : ℝ → State2 n}

theorem Experiment.link (h : Experiment d q z w) (a : Fin 3) (x : Sites n) :
    Jet (fun t => (z t).1.2.1 a x - (w t).2.1 a x) 2
      (discrepancy d q (z 0) (w 0) a x / 2) := by
  have he := (local_equations d z).mpr h.full
  have ht (t : ℝ) : HasDerivAt (fun s => (z s).1.2.1 a x - (w s).2.1 a x)
      ((w t).2.2 a x - (z t).2.2 a x) t := by
    refine (((he t).2.2.1 a x).sub (h.maxwell.2.2.1 t a x)).congr_deriv ?_
    ring
  have hv : HasDerivAt (fun s => (w s).2.2 a x - (z s).2.2 a x)
      (discrepancy d q (z 0) (w 0) a x) 0 := by
    refine ((h.maxwell.2.2.2 0 a x).sub ((he 0).2.2.2.2.2.2 a x)).congr_deriv ?_
    simp only [discrepancy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.potential]
    ring
  have hh := (Jet.of_first hv (by simp [h.electric])).integrate ht (by simp [h.potential])
  norm_num at hh
  exact hh

theorem Experiment.face (h : Experiment d q z w) (a k : Fin 3) (x : Sites n)
    (ht : Returns (fun t => flux (z t).1.2.1 a k x - flux (w t).2.1 a k x)) :
    flux (discrepancy d q (z 0) (w 0)) a k x = 0 := by
  have h₀ := (((h.link a x).add (h.link k (after a x))).sub
    (h.link a (after k x))).sub (h.link k x)
  have he := ht.coefficient (h₀.congr (by intro t; unfold flux; ring))
  unfold flux
  linarith

end SeedCore.V5.Recovery

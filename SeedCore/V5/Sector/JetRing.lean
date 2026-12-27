import SeedCore.V5.Sector.OnsetSystem
import Mathlib.RingTheory.Adjoin.FG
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
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

/-! A real function algebra also carries pairs of real observables as
complex-valued functions. All closure proofs are pointwise. -/

variable {X : Type} {A : Subalgebra ℝ (X → ℝ)}

def Rg (A : Subalgebra ℝ (X → ℝ)) (f : X → ℝ) : Prop := f ∈ A

variable {f g : X → ℝ}

theorem scalar (A : Subalgebra ℝ (X → ℝ)) (c : ℝ) : Rg A (fun _ => c) :=
  A.algebraMap_mem c

theorem Rg.add (hf : Rg A f) (hg : Rg A g) : Rg A (fun x => f x + g x) :=
  A.add_mem hf hg

theorem Rg.neg (hf : Rg A f) : Rg A (fun x => -f x) := A.neg_mem hf

theorem Rg.sub (hf : Rg A f) (hg : Rg A g) : Rg A (fun x => f x - g x) :=
  A.sub_mem hf hg

theorem Rg.mul (hf : Rg A f) (hg : Rg A g) : Rg A (fun x => f x * g x) :=
  A.mul_mem hf hg

theorem Rg.sq (hf : Rg A f) : Rg A (fun x => f x ^ 2) := A.pow_mem hf 2

theorem Rg.three {v : Fin 3 → X → ℝ} (h : ∀ i, Rg A (v i)) :
    Rg A (fun x => ∑ i, v i x) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def Cg (A : Subalgebra ℝ (X → ℝ)) (u : X → ℂ) : Prop :=
  Rg A (fun x => (u x).re) ∧ Rg A (fun x => (u x).im)

theorem constantC (A : Subalgebra ℝ (X → ℝ)) (z : ℂ) : Cg A (fun _ => z) :=
  ⟨scalar A z.re,scalar A z.im⟩

theorem Rg.cast (hf : Rg A f) : Cg A (fun x => (f x : ℂ)) :=
  ⟨hf,scalar A 0⟩

variable {u v : X → ℂ}

theorem Cg.add (hu : Cg A u) (hv : Cg A v) : Cg A (fun x => u x + v x) :=
  ⟨hu.1.add hv.1,hu.2.add hv.2⟩

theorem Cg.sub (hu : Cg A u) (hv : Cg A v) : Cg A (fun x => u x - v x) :=
  ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩

theorem Cg.mul (hu : Cg A u) (hv : Cg A v) : Cg A (fun x => u x * v x) :=
  ⟨(hu.1.mul hv.1).sub (hu.2.mul hv.2),(hu.1.mul hv.2).add (hu.2.mul hv.1)⟩

theorem Cg.conj (hu : Cg A u) : Cg A (fun x => star (u x)) := ⟨hu.1,hu.2.neg⟩

def Wg (A : Subalgebra ℝ (X → ℝ)) (p : X → SeedPair) : Prop :=
  Cg A (fun x => (p x).1) ∧ Cg A (fun x => (p x).2)

variable {p d : X → SeedPair}

theorem Wg.add (hp : Wg A p) (hd : Wg A d) : Wg A (fun x => p x + d x) :=
  ⟨hp.1.add hd.1,hp.2.add hd.2⟩

theorem Wg.sub (hp : Wg A p) (hd : Wg A d) : Wg A (fun x => p x - d x) :=
  ⟨hp.1.sub hd.1,hp.2.sub hd.2⟩

theorem Wg.scale (hp : Wg A p) (hu : Cg A u) : Wg A (fun x => u x • p x) :=
  ⟨hu.mul hp.1,hu.mul hp.2⟩

theorem Wg.matrix (hp : Wg A p) (a b c d : ℂ) : Wg A (fun x => linearStep a b c d (p x)) :=
  ⟨((constantC A a).mul hp.1).add ((constantC A b).mul hp.2),
   ((constantC A c).mul hp.1).add ((constantC A d).mul hp.2)⟩

theorem Wg.pauli_apply (hp : Wg A p) (k : Fin 3) : Wg A (fun x => pauli k (p x)) := by
  fin_cases k <;> exact hp.matrix _ _ _ _

theorem Wg.pair (hp : Wg A p) (hd : Wg A d) : Cg A (fun x => pairInner (p x) (d x)) :=
  (hp.1.conj.mul hd.1).add (hp.2.conj.mul hd.2)

theorem Wg.three {w : Fin 3 → X → SeedPair} (h : ∀ i, Wg A (w i)) :
    Wg A (fun x => ∑ i, w i x) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

end SeedCore.V5.Polynomial

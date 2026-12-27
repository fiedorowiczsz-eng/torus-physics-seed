import SeedCore.V5.Sector.JetRing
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

variable {X : Type} {A : Subalgebra ℝ (X → ℝ)}
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ} {a : X → LinkArray n}

def Dg (A : Subalgebra ℝ (X → ℝ)) (P : X → DiracSpinor) :=
  Wg A (fun x => (P x).1) ∧ Wg A (fun x => (P x).2)

def Phases (A : Subalgebra ℝ (X → ℝ)) (q : ℝ) (a : X → LinkArray n) :=
  ∀ i y, Cg A (fun x => gridLink q (a x) i y)

variable {v w : X → DiracSpinor} {u : X → ℂ}

theorem Dg.add (hv : Dg A v) (hw : Dg A w) : Dg A (fun x => v x + w x) :=
  ⟨hv.1.add hw.1,hv.2.add hw.2⟩

theorem Dg.scale (hv : Dg A v) (hu : Cg A u) : Dg A (fun x => u x • v x) :=
  ⟨hv.1.scale hu,hv.2.scale hu⟩

theorem Dg.mass (hv : Dg A v) (b : Mode) : Dg A (fun x => massOp b (v x)) := by
  cases b
  · exact ⟨hv.2.scale (constantC A (-Complex.I)),hv.1.scale (constantC A Complex.I)⟩
  · exact ⟨hv.2,hv.1⟩

theorem Dg.mean (hv : Dg A v) (b : Mode) : Rg A (fun x => moment b (v x)) :=
  ((hv.1.pair (hv.mass b).1).add (hv.2.pair (hv.mass b).2)).1

variable {ψ : X → Sites n → SeedPair} {P : X → DiracField n}

theorem Phases.kinetic (ha : Phases A q a) (hp : ∀ y, Wg A (fun x => ψ x y))
    (σ : ℝ) (y : Sites n) : Wg A (fun x => weylKin σ q (a x) (ψ x) y) := by
  have hc (i : Fin 3) : Wg A (fun x => covDiff q (a x) i (ψ x) y) :=
    (((hp (after i y)).scale (ha i y).conj).sub
      ((hp (before i y)).scale (ha i (before i y)))).scale (constantC A (2:ℂ)⁻¹)
  exact Wg.three (w := fun i x => (-(σ:ℂ) * Complex.I) • pauli i (covDiff q (a x) i (ψ x) y))
    fun i => ((hc i).pauli_apply i).scale (constantC A _)

theorem Phases.wilson (ha : Phases A q a) (hp : ∀ y, Wg A (fun x => ψ x y))
    (m r : ℝ) (y : Sites n) :
    Wg A (fun x => massWilsonOp m r q (a x) (ψ x) y) := by
  have hc : Wg A (fun x => wilsonLap q (a x) (ψ x) y) :=
    Wg.three (w := fun i x => (2 : ℂ) • ψ x y -
      star (gridLink q (a x) i y) • ψ x (after i y) -
      gridLink q (a x) i (before i y) • ψ x (before i y)) fun i =>
        (((hp y).scale (constantC A 2)).sub ((hp _).scale (ha i y).conj)).sub
          ((hp _).scale (ha i (before i y)))
  exact ((hp y).scale (constantC A m)).add (hc.scale (constantC A ((r/2:ℝ):ℂ)))

theorem Phases.WeylCurrent (ha : Phases A q a) (hp : ∀ y, Wg A (fun x => ψ x y))
    (σ : ℝ) (i : Fin 3) (y : Sites n) :
    Rg A (fun x => chiralLinkCurrent σ q (a x) (ψ x) i y) :=
  (scalar A σ).mul ((hp y).pair (((hp (after i y)).scale (ha i y).conj).pauli_apply i)).1

theorem Phases.dirac (ha : Phases A q a) (hp : ∀ y, Dg A (fun x => P x y))
    (m r : ℝ) (y : Sites n) :
    Dg A (fun x => diracWilsonH m r q (a x) (P x) y) := by
  have hl (y : Sites n) := (hp y).1
  have hr (y : Sites n) := (hp y).2
  exact ⟨(ha.kinetic (ψ := fun x j => (P x j).1) hl 1 y).add
      (ha.wilson (ψ := fun x j => (P x j).2) hr m r y),
    (ha.kinetic (ψ := fun x j => (P x j).2) hr (-1) y).add
      (ha.wilson (ψ := fun x j => (P x j).1) hl m r y)⟩

theorem Phases.current (ha : Phases A q a) (hp : ∀ y, Dg A (fun x => P x y))
    (r : ℝ) (i : Fin 3) (y : Sites n) :
    Rg A (fun x => diracWilsonCurrent r q (a x) (P x) i y) := by
  have hl := ha.WeylCurrent (ψ := fun x j => (P x j).1) (fun j => (hp j).1) 1 i y
  have hr := ha.WeylCurrent (ψ := fun x j => (P x j).2) (fun j => (hp j).2) (-1) i y
  have hw := ((hp y).1.pair ((hp (after i y)).2.scale (ha i y).conj)).add
    ((hp y).2.pair ((hp (after i y)).1.scale (ha i y).conj))
  exact (hl.add hr).add ((scalar A r).mul hw.2)

end SeedCore.V5.Polynomial

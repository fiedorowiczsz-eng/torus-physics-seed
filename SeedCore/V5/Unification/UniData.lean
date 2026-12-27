import SeedCore.V5.YangMills.B1YMComponents
import SeedCore.V5.YangMills.B1YMNoether
import SeedCore.V5.YangMills.B1YMHamiltonian
import SeedCore.V5.YangMills.B1YMCovariance

/-!
Shared SU(2) × ℝ lattice Hamiltonian. Flavour labels are independent
of the fundamental colour index. The real factor acts through a scalar
phase on each doublet. The adjoint Higgs has zero abelian charge.
A positive common weight multiplies both the matter energy and the
fermion symplectic form. The SU(2) electric unit is that of B1YM.
-/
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

inductive Mode where
  | chiral
  | scalar
  deriving DecidableEq

def massOp : Mode → DiracSpinor → DiracSpinor
  | .chiral => axial
  | .scalar => betaSpin

structure Model (ι : Type) where
  c : Couplings
  mode : Mode
  Q : ι → ℝ
  orientation : ι → ℝ
  weight : ℝ
  positive : 0 < weight

variable {ι : Type} {n : Fin 3 → ℕ}

def Model.y (d : Model ι) (i : ι) := d.c.gY * d.orientation i

abbrev Config (n : Fin 3 → ℕ) (ι : Type) :=
  (Links n × Scalar n) × LinkArray n × (ι → DoubletField n)
abbrev World (n : Fin 3 → ℕ) (ι : Type) := Config n ι × Mom n × LinkArray n

def valid (s : World n ι) : Prop := ∀ a x, IsSU2Mat (s.1.1.1 a x)

def bare (w : Config n ι) : Fields n := (w.1.1, w.1.2, 0)

def parallelLink (q : ℝ) (U : Links n) (A : LinkArray n) : Links n :=
  fun a x => star (gridLink q A a x) • U a x

def linksAt (d : Model ι) (w : Config n ι) (i : ι) : Links n :=
  parallelLink (d.Q i) w.1.1 w.2.1

def sourceY (b : Mode) (y : ℝ) (X : IsoSpinor) (K : Color) : ℝ :=
  y * (jrInner X (isoActSpinor K.val (onSpin (massOp b) X))).re

def onsiteY (b : Mode) (y : ℝ) (Φ : Color) (X : IsoSpinor) : IsoSpinor :=
  (y : ℂ) • isoActSpinor Φ.val (onSpin (massOp b) X)

variable [∀ a, NeZero (n a)]

def op (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n) (X : DoubletField n) :
    DoubletField n :=
  jrDiracH m r 0 U (asMatrices Φ) X + fun x => onsiteY b y (Φ x) (X x)

def spinH (d : Model ι) (w : Config n ι) (i : ι) : DoubletField n :=
  op d.mode d.c.m d.c.r (d.y i) (linksAt d w i) w.1.2 (w.2.2 i)

def matterTerm (d : Model ι) (w : Config n ι) (i : ι) : ℝ :=
  ∑ x, (jrInner (w.2.2 i x) (spinH d w i x)).re

variable [Fintype ι]

def vEnergy (d : Model ι) (w : Config n ι) : ℝ :=
  bosonic d.c (bare w) + d.weight * ∑ i, matterTerm d w i

def energy (d : Model ι) (s : World n ι) : ℝ :=
  kinetic s.2.1 + vEnergy d s.1 + emEnergy s.1.2.1 s.2.2

omit [∀ a, NeZero (n a)] in
def particles (d : Model ι) (s : World n ι) : ℝ :=
  d.weight * ∑ i, number (s.1.2.2 i)

omit [∀ a, NeZero (n a)] in
def push (w : Config n ι) : Mom n →L[ℝ] Config n ι :=
  let t := tangent (bare w)
  let a := (ContinuousLinearMap.fst ℝ (Links n) (Scalar n × DoubletField n)).comp t
  (a.prod (ContinuousLinearMap.snd ℝ (Electric n) (Scalar n))).prod 0

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem push_apply (w : Config n ι) (p : Mom n) :
    push w p = ((fun a x => linkSpeed (w.1.1 a x) (p.1 a x), p.2), 0, 0) := rfl

def forceU (d : Model ι) (w : Config n ι) : Mom n :=
  -(momentumDual (n := n)).symm ((fderiv ℝ (vEnergy d) w).comp (push w))

theorem forceU_pair (d : Model ι) (w : Config n ι) (p : Mom n) :
    metric (forceU d w) p = -fderiv ℝ (vEnergy d) w (push w p) := by
  change momentumDual (forceU d w) p = _
  rw [forceU, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rfl

def currentR (d : Model ι) (w : Config n ι) : LinkArray n :=
  fun a x => d.weight * ∑ i, d.Q i * jrNumberCurrent d.c.r (linksAt d w i) (w.2.2 i) a x

def speed (d : Model ι) (s : World n ι) : World n ι :=
  (((fun a x => linkSpeed (s.1.1.1 a x) (s.2.1.1 a x), s.2.1.2), -s.2.2,
    fun i => (-Complex.I) • spinH d s.1 i),
   forceU d s.1, magnetic s.1.2.1 - currentR d s.1)

def Motion (d : Model ι) (z : ℝ → World n ι) : Prop :=
  ∀ t, HasDerivAt z (speed d (z t)) t

def gaussSU (d : Model ι) (s : World n ι) (x : Sites n) : Mat2 :=
  covDivE s.1.1.1 s.2.1.1 x - (bracket (s.1.1.2 x) (s.2.1.2 x)).val -
    d.weight • ∑ i, (charge (s.1.2.2 i x)).val

def gaussR (d : Model ι) (s : World n ι) (x : Sites n) : ℝ :=
  divergence s.2.2 x - d.weight * ∑ i, d.Q i * jrDensity (s.1.2.2 i x)

def Law (d : Model ι) (s : World n ι) := (∀ x, gaussSU d s x = 0) ∧ (∀ x, gaussR d s x = 0)

def colourRHS (d : Model ι) (w : Config n ι) (a : Fin 3) (x : Sites n) (K : Color) : ℝ :=
  magneticForce w.1.1 a x K + linkResponse w.1.1 w.1.2 a x K +
    d.weight * ∑ i, jrCurrent K.val d.c.r (linksAt d w i) (w.2.2 i) a x

def phiRHS (d : Model ι) (w : Config n ι) (x : Sites n) (K : Color) : ℝ :=
  trPair (adjointLaplacian w.1.1 w.1.2 x) K.val -
    4 * d.c.lam * (trPair (w.1.2 x).val (w.1.2 x).val - d.c.v ^ 2) *
      trPair (w.1.2 x).val K.val -
    d.weight * ∑ i, sourceY d.mode (d.y i) (w.2.2 i x) K

end SeedCore.V5.Product

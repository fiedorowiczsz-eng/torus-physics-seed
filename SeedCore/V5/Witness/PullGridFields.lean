import SeedCore.V5.Witness.PullGridSites

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.PullGrid

namespace Cover

variable {n l : Fin 3 → ℕ} [∀ a, NeZero (n a)] [∀ a, NeZero (l a)]
variable {ι : Type} (p : Cover n l)

/-!
Pull back all seven dynamical variables by evaluating them at the image
of a site. Link directions, spin, colour and flavour are unchanged.
-/

def node {α : Type} (f : Sites l → α) : Sites n → α := fun x => f (p.site x)

def edge {α : Type} (f : Fin 3 → Sites l → α) : Fin 3 → Sites n → α :=
  fun a x => f a (p.site x)

def config (w : Config l ι) : Config n ι :=
  ((p.edge w.1.1, p.node w.1.2), p.edge w.2.1, fun i => p.node (w.2.2 i))

def mom (u : Mom l) : Mom n := (p.edge u.1, p.node u.2)

def world (s : World l ι) : World n ι := (p.config s.1, p.mom s.2.1, p.edge s.2.2)

theorem node_injective {α : Type} : Function.Injective (p.node (α := α)) := by
  intro f g h
  funext y
  obtain ⟨x, rfl⟩ := p.onto y
  exact congrFun h x

theorem node_zero {α : Type} [Zero α] : p.node (0 : Sites l → α) = 0 := rfl

theorem edge_zero {α : Type} [Zero α] : p.edge (0 : Fin 3 → Sites l → α) = 0 := rfl

theorem valid_iff (s : World l ι) : valid (p.world s) ↔ valid s := by
  constructor
  · intro h a y
    obtain ⟨x, rfl⟩ := p.onto y
    exact h a x
  · exact fun h a x => h a (p.site x)

/-! Local operators are compared pointwise even on the periodic seams. -/

theorem flux_site (A : LinkArray l) (a b : Fin 3) (x : Sites n) :
    flux (p.edge A) a b x = flux A a b (p.site x) := by
  simp only [flux, edge, p.forward]

theorem magnetic_site (A : LinkArray l) (a : Fin 3) (x : Sites n) :
    magnetic (p.edge A) a x = magnetic A a (p.site x) := by
  simp only [magnetic, coDiv, diff, p.flux_site, p.backward]

theorem divergence_site (E : LinkArray l) (x : Sites n) :
    divergence (p.edge E) x = divergence E (p.site x) := by
  simp only [divergence, diff, edge, p.backward]

theorem plaquette_site (U : Links l) (a b : Fin 3) (x : Sites n) :
    plaquette (p.edge U) a b x = plaquette U a b (p.site x) := by
  simp only [plaquette, edge, p.forward]

theorem magneticForce_site (U : Links l) (a : Fin 3) (x : Sites n) (K : Color) :
    magneticForce (p.edge U) a x K = magneticForce U a (p.site x) K := by
  simp only [magneticForce, planeAt, plaquette, secondCorner, thirdCorner, edge,
    p.forward, p.backward]

theorem covariantDiff_site (U : Links l) (Φ : Scalar l) (a : Fin 3) (x : Sites n) :
    covariantDiff (p.edge U) (p.node Φ) a x = covariantDiff U Φ a (p.site x) := by
  simp only [covariantDiff, edge, node, p.forward]

theorem linkResponse_site (U : Links l) (Φ : Scalar l) (a : Fin 3) (x : Sites n) (K : Color) :
    linkResponse (p.edge U) (p.node Φ) a x K = linkResponse U Φ a (p.site x) K := by
  simp only [linkResponse, covariantDiff, edge, node, p.forward]

theorem adjointLaplacian_site (U : Links l) (Φ : Scalar l) (x : Sites n) :
    adjointLaplacian (p.edge U) (p.node Φ) x = adjointLaplacian U Φ (p.site x) := by
  simp only [adjointLaplacian, covariantDiff, edge, node, p.forward, p.backward]

theorem linksAt_edge (d : Model ι) (w : Config l ι) (i : ι) :
    linksAt d (p.config w) i = p.edge (linksAt d w i) := rfl

theorem op_site (b : Mode) (m r y : ℝ) (U : Links l) (Φ : Scalar l) (X : DoubletField l)
    (x : Sites n) :
    op b m r y (p.edge U) (p.node Φ) (p.node X) x = op b m r y U Φ X (p.site x) := by
  simp only [op, Pi.add_apply, jrDiracH_hopping, asMatrices, edge, node, p.forward, p.backward]

theorem spinH_site (d : Model ι) (w : Config l ι) (i : ι) (x : Sites n) :
    spinH d (p.config w) i x = spinH d w i (p.site x) :=
  p.op_site _ _ _ _ (linksAt d w i) w.1.2 (w.2.2 i) x

theorem jrCurrent_site (K : Mat2) (r : ℝ) (U : Links l) (X : DoubletField l)
    (a : Fin 3) (x : Sites n) :
    jrCurrent K r (p.edge U) (p.node X) a x = jrCurrent K r U X a (p.site x) := by
  simp only [jrCurrent, edge, node, p.forward]

variable [Fintype ι]

theorem currentR_site (d : Model ι) (w : Config l ι) (a : Fin 3) (x : Sites n) :
    currentR d (p.config w) a x = currentR d w a (p.site x) := by
  simp only [currentR, p.linksAt_edge]
  simp only [config, jrNumberCurrent, p.jrCurrent_site]

theorem currentR_edge (d : Model ι) (w : Config l ι) :
    currentR d (p.config w) = p.edge (currentR d w) :=
  funext fun a => funext (p.currentR_site d w a)

theorem colourRHS_site (d : Model ι) (w : Config l ι) (a : Fin 3) (x : Sites n) (K : Color) :
    colourRHS d (p.config w) a x K = colourRHS d w a (p.site x) K := by
  unfold colourRHS
  simp only [p.linksAt_edge]
  simp only [config, p.magneticForce_site, p.linkResponse_site, p.jrCurrent_site]

theorem phiRHS_site (d : Model ι) (w : Config l ι) (x : Sites n) (K : Color) :
    phiRHS d (p.config w) x K = phiRHS d w (p.site x) K := by
  simp only [phiRHS, config, p.adjointLaplacian_site]
  rfl

theorem gaussSU_site (d : Model ι) (s : World l ι) (x : Sites n) :
    gaussSU d (p.world s) x = gaussSU d s (p.site x) := by
  simp only [gaussSU, world, config, mom, covDivE, edge, node, p.backward]

theorem gaussR_site (d : Model ι) (s : World l ι) (x : Sites n) :
    gaussR d (p.world s) x = gaussR d s (p.site x) := by
  simp only [gaussR, world, config, p.divergence_site, node]

theorem law_iff (d : Model ι) (s : World l ι) :
    Law d (p.world s) ↔ Law d s := by
  simp only [Law, p.gaussSU_site, p.gaussR_site, p.onto.forall]

end Cover

end SeedCore.V5.PullGrid

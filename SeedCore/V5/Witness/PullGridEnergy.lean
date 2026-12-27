import SeedCore.V5.Witness.PullGridV4
import SeedCore.V5.Unification.UniForm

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
Global sums count each lift of a vertex once. The same degree rescales
the bosonic, matter and Maxwell energies, also for non-vacuum data.
-/

theorem sum_edges (f : Fin 3 → Sites l → ℝ) :
    (∑ a, ∑ x, f a (p.site x)) = (p.degree : ℝ) * ∑ a, ∑ y, f a y := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => p.sum (f a)

theorem number_node (X : DoubletField l) :
    number (p.node X) = p.degree * number X :=
  p.sum fun y => jrDensity (X y)

theorem metric_mom (u v : Mom l) :
    metric (p.mom u) (p.mom v) = p.degree * metric u v := by
  rw [metric_apply, metric_apply, momentumForm, momentumForm, mul_add]
  exact congrArg₂ (fun x y : ℝ => x + y)
    (p.sum_edges fun a y => trPair (u.1 a y).val (v.1 a y).val)
    (p.sum fun y => trPair (u.2 y).val (v.2 y).val)

theorem kinetic_mom (u : Mom l) : kinetic (p.mom u) = p.degree * kinetic u := by
  rw [kinetic, kinetic, p.metric_mom, mul_div_assoc]

theorem wilson_edge (U : Links l) : wilson (p.edge U) = p.degree * wilson U := by
  simp only [wilson, wilsonPlaquetteAction, p.plaquette_site]
  exact p.sum_edges fun a y => wilsonPlaquetteAction U a (a+1) y / 2

theorem spatial_pull (U : Links l) (Φ : Scalar l) :
    spatial (p.edge U) (p.node Φ) = p.degree * spatial U Φ := by
  simp only [spatial, p.covariantDiff_site]
  exact p.sum_edges fun a y => trPair (covariantDiff U Φ a y)ᴴ (covariantDiff U Φ a y) / 2

theorem quartic_node (c : Couplings) (Φ : Scalar l) :
    quartic c (p.node Φ) = p.degree * quartic c Φ :=
  p.sum fun y => c.lam * (trPair (Φ y).val (Φ y).val - c.v ^ 2) ^ 2

theorem bosonic_pull (c : Couplings) (w : Config l ι) :
    bosonic c (bare (p.config w)) = p.degree * bosonic c (bare w) := by
  simp only [bosonic, bare, config, p.wilson_edge, p.spatial_pull, p.quartic_node, mul_add]

theorem emEnergy_edge (A E : LinkArray l) :
    emEnergy (p.edge A) (p.edge E) = p.degree * emEnergy A E := by
  simp only [emEnergy, p.flux_site, mul_add, ← mul_div_assoc]
  exact congrArg₂ (fun x y : ℝ => x / 2 + y / 2)
    (p.sum_edges fun a y => E a y ^ 2)
    (p.sum fun y => flux A 0 1 y ^ 2 + flux A 0 2 y ^ 2 + flux A 1 2 y ^ 2)

theorem matterEnergy_pull (m r q : ℝ) (A : LinkArray l) (X : DiracField l) :
    matterEnergy m r q (p.edge A) (p.node X) = p.degree * matterEnergy m r q A X := by
  simp only [matterEnergy, p.diracWilsonH_site]
  exact p.sum fun y => (diracInner (X y) (diracWilsonH m r q A X y)).re

theorem twoEnergy_pull (m r q : ℝ) (D P : DiracField l) (A E : LinkArray l) :
    twoSpeciesTotalEnergy m r q (p.node D) (p.node P) (p.edge A) (p.edge E) =
      p.degree * twoSpeciesTotalEnergy m r q D P A E := by
  simp only [twoSpeciesTotalEnergy, p.emEnergy_edge, p.matterEnergy_pull, mul_add]

theorem matterTerm_config (d : Model ι) (w : Config l ι) (i : ι) :
    matterTerm d (p.config w) i = p.degree * matterTerm d w i := by
  simp only [matterTerm, p.spinH_site]
  exact p.sum fun y => (jrInner (w.2.2 i y) (spinH d w i y)).re


open SeedCore.V5.B1Restrict (linkPair)

/-- Tangents use the same left-trivialized frame at each lifted link. -/
def direction (X : Dir l ι) : Dir n ι :=
  ((p.mom X.1.1, p.mom X.1.2), (p.edge X.2.1.1, p.edge X.2.1.2),
    fun i => p.node (X.2.2 i))

theorem embedDir_world (s : World l ι) (V : Dir l ι) :
    embedDir (p.world s) (p.direction V) = p.world (embedDir s V) := rfl

theorem bracket_mom (u v : Mom l) : frameBracket (p.mom u) (p.mom v) =
    p.mom (frameBracket u v) := rfl

theorem linkPair_edge (A B : LinkArray l) :
    linkPair (p.edge A) (p.edge B) = p.degree * linkPair A B :=
  p.sum_edges fun a x => A a x * B a x

theorem spinArea_node (X Y : DoubletField l) :
    spinArea (p.node X) (p.node Y) = p.degree * spinArea X Y := by
  rw [spinArea_apply, spinArea_apply, mul_left_comm (↑p.degree : ℝ) 2]
  exact congrArg (fun z : ℝ => 2 * z) (p.sum fun y => (jrInner (X y) (Y y)).im)

variable [Fintype ι]

/-- The factor on the restricted symplectic form is precisely the factor
on the restricted Hamiltonian. This accounts for unchanged time units. -/
theorem form_world (d : Model ι) (s : World l ι) (X Y : Dir l ι) :
    form d (p.world s) (p.direction X) (p.direction Y) = p.degree * form d s X Y := by
  simp only [form, world, direction, p.bracket_mom, p.metric_mom, p.linkPair_edge,
    p.spinArea_node, ← Finset.mul_sum]
  ring


theorem particles_world (d : Model ι) (s : World l ι) :
    particles d (p.world s) = p.degree * particles d s := by
  simp only [particles, world, config, p.number_node, ← Finset.mul_sum]
  ring

theorem vEnergy_config (d : Model ι) (w : Config l ι) :
    vEnergy d (p.config w) = p.degree * vEnergy d w := by
  simp only [vEnergy, p.bosonic_pull, p.matterTerm_config, ← Finset.mul_sum]
  ring

theorem energy_world (d : Model ι) (s : World l ι) :
    energy d (p.world s) = p.degree * energy d s := by
  rw [energy, energy]
  change kinetic (p.mom s.2.1) + vEnergy d (p.config s.1) +
    emEnergy (p.edge s.1.2.1) (p.edge s.2.2) = _
  rw [p.kinetic_mom, p.vEnergy_config, p.emEnergy_edge, mul_add, mul_add]

end Cover

end SeedCore.V5.PullGrid

import SeedCore.V5.YangMills.B1RestrictGauge
import SeedCore.V5.YangMills.B1RestrictCapEnergy
import SeedCore.V5.YangMills.B1RestrictPrincipal

/-!
# Niezmienniczość pełnej energii przy zmianie ramy

Weryfikacja obejmuje człony kinetyczne, gradient kowariantny, potencjał
Higgsa, pierwotny Hamiltonian JR oraz trzy rozpatrywane energie łączy.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


namespace Gauge

variable {n : Fin 3 → ℕ} {G : GaugeField n 2}

theorem site_pair (hG : ∀ x, IsUnitaryMat (G x)) (H P : Sites n → Mat2) :
    sitePair (sites G H) (sites G P) = sitePair H P :=
  Finset.sum_congr rfl fun x _ => ad_pair (hG x) _ _

theorem edge_pair (hG : ∀ x, IsUnitaryMat (G x)) (K F : NonAbelianLinks n 2) :
    edgePair (edges G K) (edges G F) = edgePair K F :=
  Finset.sum_congr rfl fun a _ => site_pair hG (K a) (F a)

theorem scalar_potential (hG : ∀ x, IsUnitaryMat (G x)) (lam v : ℝ) (H : Sites n → Mat2) :
    higgsPotential lam v (sites G H) = higgsPotential lam v H := by
  simp only [higgsPotential,sites,ad_pair (hG _)]

theorem scalar_line (G : GaugeField n 2) (H D : Sites n → Mat2) (s : ℝ) :
    changeHiggs (sites G H) (sites G D) s = sites G (changeHiggs H D s) := by
  funext x
  simp only [sites,changeHiggs,ad,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]

theorem kinetic_invariant (hG : ∀ x, IsUnitaryMat (G x)) (F : NonAbelianLinks n 2)
    (P : Sites n → Mat2) : kinetic (edges G F) (sites G P) = kinetic F P := by
  rw [kinetic,edge_pair hG,site_pair hG,kinetic]

variable [∀ a, NeZero (n a)] {W : GaugeAction n}

def invariant (W : GaugeAction n) : Prop :=
  ∀ R : GaugeField n 2, (∀ x, IsUnitaryMat (R x)) →
    ∀ U, W (nonAbelianGaugeTransform R U) = W U

theorem wilson_invariant (q : ℝ) : invariant (wilsonEnergy (n := n) q) := by
  intro R hR U
  simp only [wilsonEnergy,faceSum,wilsonPlaquetteAction_gauge_invariant R hR]

theorem principal_invariant (q : ℝ) : invariant (principalEnergy (n := n) q) :=
  principal_gauge q

theorem cap_invariant (q : ℝ) : invariant (capEnergy (n := n) q) :=
  capEnergy_gauge q

theorem scalar_gradient (hG : ∀ x, IsUnitaryMat (G x)) (U : NonAbelianLinks n 2)
    (H : Sites n → Mat2) :
    higgsSpatial (nonAbelianGaugeTransform G U) (sites G H) = higgsSpatial U H := by
  unfold higgsSpatial
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [nonAbelianGaugeTransform,sites,transport (hG (after a x)),ad_difference,ad_pair (hG x)]

theorem spin_energy (hG : ∀ x, IsUnitaryMat (G x)) (m r gY : ℝ)
    (U : NonAbelianLinks n 2) (H : Sites n → Mat2) (Y : DoubletField n) :
    jrEnergy m r gY (nonAbelianGaugeTransform G U) (sites G H) (spin G Y) =
      jrEnergy m r gY U H Y := by
  unfold jrEnergy
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : jrDiracH m r gY (nonAbelianGaugeTransform G U) (sites G H) (spin G Y) x =
      isoActSpinor (G x) (jrDiracH m r gY U H Y x) :=
    jrDiracH_su2_gauge_covariant m r gY G hG U H Y x
  rw [he,spin,jrInner_unitary (hG x)]

theorem full_invariant (hW : invariant W) (hG : ∀ x, IsUnitaryMat (G x)) (lam v m r gY : ℝ)
    (U F : NonAbelianLinks n 2) (H P : Sites n → Mat2) (Y : DoubletField n) :
    fullEnergyWith W lam v m r gY (nonAbelianGaugeTransform G U) (edges G F)
      (sites G H) (sites G P) (spin G Y) = fullEnergyWith W lam v m r gY U F H P Y := by
  rw [fullEnergyWith,kinetic_invariant hG,hW G hG,higgsMatter,scalar_gradient hG,
    scalar_potential hG,spin_energy hG]
  rfl

end Gauge

end SeedCore.V5.B1Restrict

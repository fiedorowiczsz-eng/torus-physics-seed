import SeedCore.V5.Sector.UniHiggsSolutions
import SeedCore.V5.Sector.OnsetComplete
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

namespace SeedCore.V5.Response

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.V5.LockU (Fixed)
open Filter Topology

/-- Distinct responses at the *same* couplings and the *same* gauge group.
Each state is a solution of the unrestricted equations. No exhaustiveness
claim is made about other initial conditions. -/
structure YukawaResponses (c : Couplings) (b : Mode) (q : ℝ) : Prop where
  stationary : ∃ P D : ℝ → DiracField twoSites,
    Certified (quartet c b q) (frozen (P 0) (D 0) 0 0) 0
      (fun t => frozen (P t) (D t) 0 0) ∧
    (∀ t, Law (quartet c b q) (frozen (P t) (D t) 0 0)) ∧
    (∀ t x, diracInner (P t x) (D t x) = 0 ∧ 0 < diracDensity (P t x) ∧
      diracDensity (P t x) = diracDensity (D t x) ∧ moment b (P t x) ≠ 0 ∧
      moment b (P t x) = moment b (D t x) ∧ source c b (P t x) (D t x) = 0)
  periodic : ∃ (P D : ℝ → DiracField twoSites) (h v : ℝ → ℝ),
    Certified (quartet c b q) (frozen (P 0) (D 0) 0 0) 0
      (fun t => lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t)) ∧
    h 0 = 1 ∧ v 0 = 0 ∧ (∀ t, 1 / 2 ≤ h t ∧ h t ≤ 1) ∧
    (∀ t, Law (quartet c b q) (lock (P t) (D t) 0 0 (fun _ => h t) (fun _ => v t))) ∧
    (∀ t x, diracInner (P t x) (D t x) = 0 ∧ 0 < diracDensity (P t x) ∧
      diracDensity (P t x) = diracDensity (D t x) ∧ source c b (P t x) (D t x) = 9*c.lam/8) ∧
    ∃ T : ℝ, 0 < T ∧ (∀ t, h (t + T) = h t ∧ v (t + T) = v t) ∧
      ∃ s, 0 < s ∧ s < T ∧ h s = 1/2 ∧ v s = 0
  delayed : ∃! z : ℝ → RState, z 0 = launch ∧ Solves c b q z ∧
    Certified (quartet c b q) (toWorld launch) 0 (toWorld ∘ z) ∧
    (∀ t, Fixed (toWorld (z t)) ∧ Law (quartet c b q) (toWorld (z t)) ∧
      particles (quartet c b q) (toWorld (z t)) = 2) ∧
    (∀ x, driveY c b z x 0 = 0) ∧
    Jet (faceB z) 2 (-q) ∧ Jet (driveY c b z 0) 4 (-2*c.gY^2*q^2) ∧
    Jet (excess z 0) 6 (c.gY^2*q^2/15) ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), driveY c b z 0 t < 0 ∧ 1 < (z t).2.2.1 0 ∧ faceB z t ≠ 0)

theorem same_couplings (c : Couplings) (b : Mode) (q : ℝ)
    (hm : c.m = 0) (hr : c.r = 0) (hl : 0 < c.lam) (hv : c.v^2 = 1)
    (hy : c.gY ≠ 0) (hq : q ≠ 0) :
    YukawaResponses c b q :=
  ⟨constant_example (Or.inr hv) hy b q,
    oscillatory_example (Or.inr hm) hl hy hv q,
    late_higgs c b q hm hr (Or.inr hv) hy hq⟩

end SeedCore.V5.Response

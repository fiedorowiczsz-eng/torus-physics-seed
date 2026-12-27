import SeedCore.V5.Charge.ChargeCPeriodic
import SeedCore.V5.Charge.ChargeCResults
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

open SeedCore.V5.ChargeC
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def CliffordRigid (n : Fin 3 → ℕ) (b : Mode) (m r y : ℝ) : Prop :=
  if r = 0 then FourActive n b m y else WilsonRigid n b m r y

/-- All pointwise Hermitian generators which commute with the entire
family of colour/Higgs operators, before imposing any real link transport.
The nontrivial alternatives are not automatically gauge charges. -/
theorem pointwise_test (n : Fin 3 → ℕ) [∀ a, NeZero (n a)]
    (b : Mode) (m r y : ℝ) :
    (∀ T : Sites n → Internal, PointwiseCommutant (massOp b) m r y T →
      (∀ x, HermitianCharge (T x)) → GlobalScalar T) ↔ CliffordRigid n b m r y := by
  unfold CliffordRigid
  split
  next h =>
    subst r
    constructor
    · intro h
      by_contra he
      obtain ⟨T,ht,hu,hv⟩ := naive_nonscalar he
      exact hv (h T ht hu)
    · exact fun he _ ht _ => naive_scalar he ht
  next hr =>
    constructor
    · intro h
      by_contra he
      obtain ⟨ht,hu,hv⟩ := wilson_nonscalar hr he
      exact hv (h _ ht hu)
    · exact fun he _ ht _ => wilson_global hr he ht

/-- In a sector admitting a non-scalar generator the actual hopping
law still fixes the joint action. In particular a nontrivial spin
generator alone cannot create a new electromagnetic charge assignment. -/
theorem operator_vs_gauge (d : Model Unit) {x y : Sites n} (hxy : x ≠ y)
    (hr : ¬ CliffordRigid n d.mode d.c.m d.c.r (d.y ())) :
    (∃ T : Sites n → Internal, PointwiseCommutant (massOp d.mode) d.c.m d.c.r (d.y ()) T ∧
      (∀ z, HermitianCharge (T z)) ∧ ¬ GlobalScalar T) ∧
    (∀ R : JointAction n Unit, JointGaugeTest d R ↔ R = jointPhase d) := by
  refine ⟨?_,fun _ => joint_gauge_iff hxy⟩
  have hn := mt (pointwise_test n d.mode d.c.m d.c.r (d.y ())).mp hr
  by_contra he
  exact hn fun T ht hs => Classical.byContradiction fun h => he ⟨T,ht,hs,h⟩

end SeedCore.V5.Product

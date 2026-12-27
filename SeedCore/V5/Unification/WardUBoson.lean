import SeedCore.V5.Unification.UniData
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.YangMills.B1YMHomogeneous
import SeedCore.V5.Unification.WardUSpin
import SeedCore.V5.Unification.WardUContinuity

set_option autoImplicit false
set_option maxHeartbeats 500000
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
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.WardU

/-!
The purely bosonic identity is static. Insert the zero spinor into the
36A virtual-work identity, and localize the generator at one vertex.
Only the values of the links at this configuration enter the argument.
-/

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- A transverse test of the incoming edge must use Ad(U)K in the frame
of that edge. The Higgs test is the generator of the adjoint action. -/
theorem flux_test (w : Config n ι) (p : Mom n) (hu : ∀ a y, IsUnitaryMat (w.1.1 a y))
    (x : Sites n) (K : Color) :
    trPair (SeedCore.V5.B1YM.flux (bare w) p x) K.val =
      (∑ a, (trPair (p.1 a x).val K.val -
        trPair (p.1 a (before a x)).val (adj (hu a (before a x)) K).val)) -
      trPair (p.2 x).val (bracket K (w.1.2 x)).val := by
  simp only [SeedCore.V5.B1YM.flux, bare, covDivE, trPair_sub_left, trPair_sum,
    trPair_incoming, trPair_torque, adj]

/-- Local bosonic cancellation including the dynamic adjoint Higgs. -/
theorem bosonic_cancellation (c : Couplings) (w : Config n ι)
    (hu : ∀ a y, IsUnitaryMat (w.1.1 a y)) (x : Sites n) (K : Color) :
    trPair (SeedCore.V5.B1YM.flux (bare w) (force c (bare w)) x) K.val = 0 := by
  let L : Scalar n := fun y => if y = x then K else 0
  have hw := (flux_pair (bare w) (force c (bare w)) hu L).trans
    (congrArg (fun r : ℝ => -r) (noether_work c (bare w) hu L))
  have hz (y : Sites n) : isoActSpinor (L y).val ((bare w).2.2 y) = 0 :=
    map_zero (isoTensor (L y).val)
  simp only [hz, vacuum_inner, Complex.zero_im, Finset.sum_const_zero, mul_zero,
    neg_zero] at hw
  rw [Finset.sum_eq_single x] at hw
  · simpa [L] using hw
  · intro y _ h
    simp [L, h, trPair]
  · simp

variable [Fintype ι]

theorem electric_split (d : Model ι) (w : Config n ι) (a : Fin 3) (x : Sites n) (K : Color) :
    colourRHS d w a x K = trPair ((force d.c (bare w)).1 a x).val K.val +
      d.weight * ∑ i, jrCurrent K.val d.c.r (linksAt d w i) (w.2.2 i) a x := by
  rw [← electricRHS_eq]
  simp only [electricRHS, bare, vacuum_current, add_zero, colourRHS]

theorem higgs_split (d : Model ι) (w : Config n ι) (x : Sites n) (K : Color) :
    phiRHS d w x K = trPair ((force d.c (bare w)).2 x).val K.val -
      d.weight * ∑ i, sourceY d.mode (d.y i) (w.2.2 i x) K := by
  rw [← higgsRHS_eq]
  simp only [higgsRHS, bare, Pi.zero_apply, vacuum_yukawa, sub_zero, phiRHS]

/-- Exact virtual work at x for the component right hand sides. This
identity needs no time derivatives and no calibration of a Hamiltonian. -/
theorem local_force_balance (d : Model ι) (w : Config n ι)
    (hu : ∀ a y, IsUnitaryMat (w.1.1 a y)) (x : Sites n) (K : Color) :
    (∑ a, (colourRHS d w a x K -
      colourRHS d w a (before a x) (adj (hu a (before a x)) K))) -
      phiRHS d w x (bracket K (w.1.2 x)) =
    d.weight * ∑ i, colourExchange d w i x K := by
  have hz := bosonic_cancellation d.c w hu x K
  rw [flux_test w _ hu] at hz
  let Δ := fun (a : Fin 3) (i : ι) =>
    jrCurrent K.val d.c.r (linksAt d w i) (w.2.2 i) a x -
    jrCurrent (adj (hu a (before a x)) K).val d.c.r (linksAt d w i) (w.2.2 i) a (before a x)
  have he (a : Fin 3) :
      colourRHS d w a x K - colourRHS d w a (before a x) (adj (hu a (before a x)) K) =
        (trPair ((force d.c (bare w)).1 a x).val K.val -
          trPair ((force d.c (bare w)).1 a (before a x)).val (adj (hu a (before a x)) K).val) +
        d.weight * ∑ i, Δ a i := by
    rw [electric_split, electric_split, add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
  have hdiv : (∑ a, ∑ i, Δ a i) =
      ∑ i, jrCovDiv K.val d.c.r (linksAt d w i) (w.2.2 i) x := by
    rw [Finset.sum_comm]
    simp only [jrCovDiv, linksAt_transport, Δ, adj]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdiv, higgs_split, sub_eq_zero.mp hz]
  simp only [colourExchange, Finset.sum_add_distrib]
  ring

end SeedCore.V5.WardU

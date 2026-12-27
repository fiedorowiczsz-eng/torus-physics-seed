import SeedCore.V5.Unification.UniTrajectories
import SeedCore.V5.Sector.SpinUInitial
import SeedCore.V5.Witness.LightUWitness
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

namespace SeedCore.V5.LightU

open SeedCore.V5.Product

/-- The submanifold below is smaller than the chiral fixed space.
    Its extra relations enforce exactly zero colour current. -/
theorem lift_sector (s : Reduced) : SpinU.Sector (lift s) := by
  refine ⟨?_,?_,?_,?_,(lift_frozen s).2.2.2.2.1⟩
  · intro a x
    exact (one_mul _).trans (mul_one _).symm
  · intro a x
    exact ⟨0,(zero_smul _ _).symm⟩
  · intro x
    exact ⟨1,(one_smul _ _).symm⟩
  · intro x
    exact ⟨0,(zero_smul _ _).symm⟩

theorem lift_fixed (s : Reduced) : SpinU.sigma (lift s) = lift s :=
  (SpinU.fixed_iff _).mpr (lift_sector s)

variable {l : ℝ} {hl : 0 ≤ l} {b : Mode} {q : ℝ} {z : Path} {a : Plane}

theorem slice_propagates {s₀ : Reduced}
    (h₀ : z 0 = lift s₀) (h : Motion (model l hl b q) z) :
    ∃! s : ℝ → Reduced, s 0 = s₀ ∧ Orbit q s ∧ z = path s := by
  obtain ⟨s,⟨hs,ho⟩,hu⟩ := orbit_global q s₀
  have he : z 0 = path s 0 := h₀.trans (congrArg lift hs.symm)
  exact ⟨s,⟨hs,ho,h.equality ((local_equations _ _).mp (ho.local_system l hl b)) he⟩,
    fun _ hy => hu _ ⟨hy.1,hy.2.1⟩⟩

structure Unified (l : ℝ) (hl : 0 ≤ l) (b : Mode) (q : ℝ) (a : Plane) (z : Path) : Prop where
  witness : Witness l hl b q a z
  full : Certified (model l hl b q) (lift (initial a)) 0 z
  symmetry : SpinU.sigma (lift (initial a)) = lift (initial a)
  fixed : ∀ t, SpinU.sigma (z t) = z t
  aligned : ∀ t, SpinU.Aligned (model l hl b q) (z t)
  balanced : ∀ t i, SeedCore.V5.B1Restrict.scalarBalanced pole l 1
    ((model l hl b q).y i) ((z t).1.2.2 i)
  energy : ∀ t, Product.energy (model l hl b q) (z t) =
    jrCoupledEnergy pole 0 0 0 q (PairN.paired pole (P z) (D z) t, A z t, E z t)
  parameter : ∃! s : ℝ → Reduced, s 0 = initial a ∧ Orbit q s ∧ z = path s

theorem Witness.unify (hw : Witness l hl b q a z) : Unified l hl b q a z := by
  have hm := (local_equations _ _).mp hw.equations
  have hs : SpinU.Sector (z 0) := by rw [hw.start]; exact lift_sector _
  have hx := SpinU.initial_sector rfl rfl rfl (Or.inr (one_pow 2))
    hm (hw.physical 0) hs (funext (hw.frozen 0).2.1) (hw.frozen 0).2.2.2.1
  exact ⟨hw, certify hw.start hm hw.physical, lift_fixed _,
    fun t => (hx t).2.1,fun t => (hx t).2.2.2.1,
    fun t => (hx t).2.2.2.2.1,hw.energy_match,slice_propagates hw.start hm⟩

/-- Only the shape of the data at the origin is tested. -/
theorem initial_only (h₀ : z 0 = lift (initial a)) (h : Motion (model l hl b q) z) :
    Unified l hl b q a z := by
  obtain ⟨s,⟨hs,ho,rfl⟩,_⟩ := slice_propagates h₀ h
  exact (ho.witness hs l hl b).unify

end SeedCore.V5.LightU

import SeedCore.V5.Sector.LockUEnergy
import SeedCore.V5.Unification.UniLocal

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
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! The momentum force is defined by the full Fréchet differential.
An invariant function has equivariant differential under a continuous
linear involution. This argument needs no restriction to the physical
manifold. It also handles the total definition of fderiv at a point of
nondifferentiability, so regularity is not an extra premise here. -/

theorem differential_invariant {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (hT : Function.Involutive T) (F : V → ℝ)
    (hF : ∀ x, F (T x) = F x) (w v : V) :
    fderiv ℝ F (T w) (T v) = fderiv ℝ F w v := by
  have he : F ∘ T = F := funext hF
  by_cases hd : DifferentiableAt ℝ F (T w)
  · have h := hd.hasFDerivAt.comp w T.hasFDerivAt
    rw [he] at h
    exact DFunLike.congr_fun h.fderiv.symm v
  · have hn : ¬ DifferentiableAt ℝ F w := by
      intro hx
      apply hd
      have hh : DifferentiableAt ℝ F (T (T w)) := by rwa [hT w]
      have h := hh.comp (T w) T.differentiableAt
      rwa [he] at h
    exact (DFunLike.congr_fun (fderiv_zero_of_not_differentiableAt hd) (T v)).trans
      (DFunLike.congr_fun (fderiv_zero_of_not_differentiableAt hn) v).symm

variable {n : Fin 3 → ℕ}

theorem linkSpeed_transform (k : Mirror) (U : Mat2) (E : Color) :
    linkSpeed (rotate k U) (rotateC k E) = rotate k (linkSpeed U E) :=
  linkSpeed_gauge (sigma_unitary k) _ _ _

theorem push_transform (k : Mirror) (w : Config n Four) (p : Mom n) :
    push (configMap k w) (momMap k p) = configMap k (push w p) := by
  apply Prod.ext
  · exact Prod.ext (funext fun a => funext fun x => linkSpeed_transform k (w.1.1 a x) (p.1 a x)) rfl
  · exact Prod.ext rfl (map_zero (spinMapF k)).symm

variable [∀ a, NeZero (n a)]

theorem forceU_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Config n Four) :
    forceU (quartet c b q) (configMap k w) = momMap k (forceU (quartet c b q) w) := by
  apply metric_ext
  intro v
  obtain ⟨p, rfl⟩ := Function.Involutive.surjective (momMap_twice k) v
  rw [metric_transform, forceU_pair, forceU_pair, push_transform]
  exact congrArg Neg.neg (differential_invariant (configMap (n := n) k) (configMap_twice k)
    (vEnergy (quartet c b q)) (vEnergy_invariant k c b q) w (push w p))

/-- Equivariance of the vector field at every ambient state. -/
theorem speed_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (s : World n Four) :
    speed (quartet c b q) (symmetry k s) = symmetry k (speed (quartet c b q) s) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · funext a x
        exact linkSpeed_transform k (s.1.1.1 a x) (s.2.1.1 a x)
      · rfl
    · apply Prod.ext
      · rfl
      · funext i x
        change (-Complex.I) • spinH (quartet c b q) (configMap k s.1) i x =
          isoActSpinor (spinMat k i) ((-Complex.I) • spinH (quartet c b q) s.1 (flavour k i) x)
        rw [spinH_transform, isoAct_complex]
  · apply Prod.ext
    · exact forceU_transform k c b q s.1
    · exact congrArg (magnetic s.1.2.1 - ·) (currentR_transform k c b q s.1)

/-- Full unrestricted trajectories transform, without assuming valid data,
Gauss, axial sources, or any of the fixed-space equations. -/
theorem motion_transform (k : Mirror) {c : Couplings} {b : Mode} {q : ℝ}
    {z : ℝ → World n Four} (h : Motion (quartet c b q) z) :
    Motion (quartet c b q) (fun t => symmetry k (z t)) := by
  intro t
  change HasDerivAt _ (speed (quartet c b q) (symmetry k (z t))) t
  rw [speed_transform]
  exact transform_deriv (symmetry k) (h t)

theorem motion_iff (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → World n Four) :
    Motion (quartet c b q) (fun t => symmetry k (z t)) ↔ Motion (quartet c b q) z := by
  refine ⟨fun h => ?_, motion_transform k⟩
  have hh := motion_transform k h
  have he : (fun t => symmetry k (symmetry k (z t))) = z :=
    funext fun t => symmetry_involutive k (z t)
  rwa [he] at hh

theorem localSystem_iff (k : Mirror) {c : Couplings} {b : Mode} {q : ℝ}
    (hc : Calibrated (quartet c b q) n) (z : ℝ → World n Four) :
    LocalSystem (quartet c b q) (fun t => symmetry k (z t)) ↔
      LocalSystem (quartet c b q) z := by
  rw [local_iff hc, local_iff hc, motion_iff]

end SeedCore.V5.LockU

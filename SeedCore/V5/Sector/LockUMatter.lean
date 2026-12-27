import SeedCore.V5.Sector.LockUAction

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

/-! The two spin matrices commute with both possible Dirac mass blocks
because they act on colour only.  The sign in the transformed Higgs field
is precisely the change of orientation of the Yukawa coupling. -/

variable {n : Fin 3 → ℕ}

theorem massOp_linear (b : Mode) : SpinLinear (massOp b) := by
  cases b
  · exact axial_linear
  · exact betaSpin_linear

theorem spin_tensor (k : Mirror) (i : Four) (M : Mat2) (X : IsoSpinor) :
    isoActSpinor (rotate k M) (isoActSpinor (spinMat k i) X) =
      isoActSpinor (spinMat k i) (isoActSpinor M X) := by
  rw [← spinMat_rotate k i, ← actSpinor_mul, Matrix.mul_assoc,
    (spinMat_unitary k i).1, Matrix.mul_one, actSpinor_mul]

theorem onsiteY_transform (k : Mirror) (i : Four) (b : Mode) (y : ℝ)
    (K : Color) (X : IsoSpinor) :
    onsiteY b y (rotateH k K) (isoActSpinor (spinMat k i) X) =
      isoActSpinor (spinMat k i) (onsiteY b (y * parity k) K X) := by
  rw [onsiteY, onsiteY, rotateH_apply, Submodule.coe_smul, rotateC_val,
    ← Complex.coe_smul, actSpinor_smul, onSpin_comm (massOp_linear b),
    spin_tensor, isoAct_complex, smul_smul, Complex.ofReal_mul]

theorem density_transform (k : Mirror) (i : Four) (X : IsoSpinor) :
    jrDensity (isoActSpinor (spinMat k i) X) = jrDensity X := by
  have h := jrInner_unitary (spinMat_unitary k i) X X
  rw [jrInner_self, jrInner_self] at h
  exact Complex.ofReal_injective h

theorem charge_transform (k : Mirror) (i : Four) (X : IsoSpinor) :
    charge (isoActSpinor (spinMat k i) X) = rotateC k (charge X) := by
  rw [charge_gauge (spinMat_unitary k i)]
  exact Subtype.ext (spinMat_rotate k i (charge X).val)

theorem number_transform (k : Mirror) (X : Four → DoubletField n) (i : Four) :
    number (spinMapF k X i) = number (X (flavour k i)) := by
  simp only [number, spinMapF_apply, density_transform]

theorem particles_symmetry (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ) (s : World n Four) :
    particles (quartet c b q) (symmetry k s) = particles (quartet c b q) s := by
  simp only [particles, symmetry_apply, configMap_apply, number_transform]
  exact congrArg ((quartet c b q).weight * ·)
    (Equiv.sum_comp (flavour k) (fun i => number (s.1.2.2 i)))

variable [∀ a, NeZero (n a)]

theorem linksAt_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Config n Four) (i : Four) :
    linksAt (quartet c b q) (configMap k w) i =
      nonAbelianGaugeTransform (fun _ => spinMat k i) (linksAt (quartet c b q) w (flavour k i)) := by
  funext a x
  simp only [linksAt, parallelLink, flavour_Q, configMap_apply, linksMap_apply,
    nonAbelianGaugeTransform, Matrix.mul_smul, Matrix.smul_mul, spinMat_rotate]

/-- At zero Yukawa coupling the Higgs argument drops out of the hopping operator. -/
theorem hopping_transform (m r : ℝ) (G : Mat2) (hG : IsUnitaryMat G)
    (U : Links n) (Φ Ψ : Sites n → Mat2) (X : DoubletField n) (x : Sites n) :
    jrDiracH m r 0 (nonAbelianGaugeTransform (fun _ => G) U) Ψ
      (fun y => isoActSpinor G (X y)) x = isoActSpinor G (jrDiracH m r 0 U Φ X x) := by
  simpa only [jrDiracH_hopping, onsite, Complex.ofReal_zero, zero_smul, add_zero] using
    jrDiracH_su2_gauge_covariant m r 0 (fun _ => G) (fun _ => hG) U Φ X x

theorem spinH_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Config n Four) (i : Four) (x : Sites n) :
    spinH (quartet c b q) (configMap k w) i x =
      isoActSpinor (spinMat k i) (spinH (quartet c b q) w (flavour k i) x) := by
  rw [spinH, spinH, linksAt_transform, flavour_y]
  let d := quartet c b q
  let G := spinMat k i
  let X := w.2.2 (flavour k i)
  change jrDiracH c.m c.r 0 (nonAbelianGaugeTransform (fun _ => G) (linksAt d w (flavour k i)))
      (asMatrices (scalarMap k w.1.2)) (fun y => isoActSpinor G (X y)) x +
      onsiteY b (d.y i) (rotateH k (w.1.2 x)) (isoActSpinor G (X x)) =
    isoActSpinor G (jrDiracH c.m c.r 0 (linksAt d w (flavour k i)) (asMatrices w.1.2) X x +
      onsiteY b (d.y i * parity k) (w.1.2 x) (X x))
  rw [hopping_transform _ _ G (spinMat_unitary k i) _ (asMatrices w.1.2)]
  unfold G
  rw [onsiteY_transform]
  exact (map_add (isoTensor (spinMat k i)) _ _).symm

theorem matterTerm_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Config n Four) (i : Four) :
    matterTerm (quartet c b q) (configMap k w) i =
      matterTerm (quartet c b q) w (flavour k i) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [spinH_transform]
  exact congrArg Complex.re (jrInner_unitary (spinMat_unitary k i) _ _)

theorem jrCurrent_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Config n Four) (i : Four) (K : Mat2) :
    jrCurrent (rotate k K) c.r (linksAt (quartet c b q) (configMap k w) i)
      ((configMap k w).2.2 i) =
    jrCurrent K c.r (linksAt (quartet c b q) w (flavour k i)) (w.2.2 (flavour k i)) := by
  rw [linksAt_transform, ← spinMat_rotate k i]
  funext a x
  exact jrCurrent_gauge K c.r _ _ (fun _ => spinMat k i) (fun _ => spinMat_unitary k i) a x

theorem currentR_transform (k : Mirror) (c : Couplings) (b : Mode) (q : ℝ)
    (w : Config n Four) :
    currentR (quartet c b q) (configMap k w) = currentR (quartet c b q) w := by
  let d := quartet c b q
  funext a x
  refine congrArg (d.weight * ·) ?_
  let f (i : Four) := d.Q i * jrNumberCurrent d.c.r (linksAt d w i) (w.2.2 i) a x
  refine Eq.trans ?_ (Equiv.sum_comp (flavour k) f)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := jrCurrent_transform k c b q w i 1
  rw [rotate_one] at h
  unfold f d
  rw [flavour_Q]
  exact congrArg ((quartet c b q).Q i * ·) (congrFun (congrFun h a) x)

end SeedCore.V5.LockU

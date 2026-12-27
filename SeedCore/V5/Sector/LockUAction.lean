import SeedCore.V5.Sector.LockUAlgebra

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

/-! The two reflections as continuous real-linear maps.  These maps act
on the entire ambient space and leave both real Maxwell variables alone. -/

variable {n : Fin 3 → ℕ}

def linksMap (k : Mirror) : Links n →L[ℝ] Links n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U a x => rotate k (U a x)
      map_add' := by
        intro U W
        funext a x
        simp only [rotate, Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c U
        funext a x
        simp only [rotate, Pi.smul_apply, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }

def scalarMap (k : Mirror) : Scalar n →L[ℝ] Scalar n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Φ x => rotateH k (Φ x)
      map_add' := fun Φ Ψ => funext fun x => map_add (rotateH k) (Φ x) (Ψ x)
      map_smul' := fun c Φ => funext fun x => map_smul (rotateH k) c (Φ x) }

def electricMap (k : Mirror) : Electric n →L[ℝ] Electric n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun E a x => rotateC k (E a x)
      map_add' := fun E F => funext fun a => funext fun x => map_add (rotateC k) (E a x) (F a x)
      map_smul' := fun c E => funext fun a => funext fun x => map_smul (rotateC k) c (E a x) }

def spinMapF (k : Mirror) : (Four → DoubletField n) →L[ℝ] (Four → DoubletField n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X i x => isoTensor (spinMat k i) (X (flavour k i) x)
      map_add' := by
        intro X Y
        funext i x
        exact map_add (isoTensor (spinMat k i)) _ _
      map_smul' := by
        intro c X
        funext i x
        exact map_smul (isoTensor (spinMat k i)) c _ }

def configMap (k : Mirror) : Config n Four →L[ℝ] Config n Four :=
  ((linksMap k).prodMap (scalarMap k)).prodMap
    ((ContinuousLinearMap.id ℝ (LinkArray n)).prodMap (spinMapF k))

def momMap (k : Mirror) : Mom n →L[ℝ] Mom n :=
  (electricMap k).prodMap (scalarMap k)

def symmetry (k : Mirror) : World n Four →L[ℝ] World n Four :=
  (configMap k).prodMap ((momMap k).prodMap (ContinuousLinearMap.id ℝ (LinkArray n)))

theorem linksMap_apply (k : Mirror) (U : Links n) (a : Fin 3) (x : Sites n) :
    linksMap k U a x = rotate k (U a x) := rfl

theorem scalarMap_apply (k : Mirror) (Φ : Scalar n) (x : Sites n) :
    scalarMap k Φ x = rotateH k (Φ x) := rfl

theorem electricMap_apply (k : Mirror) (E : Electric n) (a : Fin 3) (x : Sites n) :
    electricMap k E a x = rotateC k (E a x) := rfl

theorem spinMapF_apply (k : Mirror) (X : Four → DoubletField n) (i : Four) (x : Sites n) :
    spinMapF k X i x = isoActSpinor (spinMat k i) (X (flavour k i) x) := rfl

theorem configMap_apply (k : Mirror) (w : Config n Four) :
    configMap k w = ((linksMap k w.1.1, scalarMap k w.1.2), w.2.1, spinMapF k w.2.2) := rfl

theorem momMap_apply (k : Mirror) (p : Mom n) :
    momMap k p = (electricMap k p.1, scalarMap k p.2) := rfl

theorem symmetry_apply (k : Mirror) (s : World n Four) :
    symmetry k s = (configMap k s.1, momMap k s.2.1, s.2.2) := rfl

theorem linksMap_twice (k : Mirror) (U : Links n) : linksMap k (linksMap k U) = U :=
  funext fun a => funext fun x => rotate_twice k (U a x)

theorem scalarMap_twice (k : Mirror) (Φ : Scalar n) : scalarMap k (scalarMap k Φ) = Φ :=
  funext fun x => rotateH_twice k (Φ x)

theorem electricMap_twice (k : Mirror) (E : Electric n) : electricMap k (electricMap k E) = E :=
  funext fun a => funext fun x => rotateC_twice k (E a x)

theorem spinMapF_twice (k : Mirror) (X : Four → DoubletField n) :
    spinMapF k (spinMapF k X) = X := by
  funext i x
  rw [spinMapF_apply, spinMapF_apply, ← actSpinor_mul, spinMat_sq, flavour_twice, actSpinor_one]

theorem configMap_twice (k : Mirror) (w : Config n Four) : configMap k (configMap k w) = w := by
  simp only [configMap_apply, linksMap_twice, scalarMap_twice, spinMapF_twice]

theorem momMap_twice (k : Mirror) (p : Mom n) : momMap k (momMap k p) = p := by
  simp only [momMap_apply, electricMap_twice, scalarMap_twice]

theorem symmetry_involutive (k : Mirror) : Function.Involutive (symmetry (n := n) k) := by
  intro s
  simp only [symmetry_apply, configMap_twice, momMap_twice]

theorem valid_symmetry (k : Mirror) {s : World n Four} (hs : valid s) : valid (symmetry k s) := by
  intro a x
  change IsSU2Mat (rotate k (s.1.1.1 a x))
  rw [← lift_rotate]
  exact su2_mul (su2_mul (Tilt.group_axis (sigma_sq k)) (hs a x))
    (su2_dagger (Tilt.group_axis (sigma_sq k)))

theorem valid_symmetry_iff (k : Mirror) (s : World n Four) : valid (symmetry k s) ↔ valid s := by
  refine ⟨fun h => ?_, valid_symmetry k⟩
  simpa only [symmetry_involutive k s] using valid_symmetry k h

/-- Common fixed space of the two symmetries. -/
def Fixed (s : World n Four) : Prop := ∀ k, symmetry k s = s

theorem rotate_commute (M : Mat2) :
    rotate .z (rotate .x M) = rotate .x (rotate .z M) := by
  simp only [rotate, sigma, herm]
  calc
    _ = (Tilt.axisZ.val * Tilt.axisX.val) * M * (Tilt.axisX.val * Tilt.axisZ.val) := by
      simp only [Matrix.mul_assoc]
    _ = (Tilt.axisX.val * Tilt.axisZ.val) * M * (Tilt.axisZ.val * Tilt.axisX.val) := by
      rw [Tilt.axes_anti, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem rotateC_commute (K : Color) : rotateC .z (rotateC .x K) = rotateC .x (rotateC .z K) :=
  Subtype.ext (rotate_commute K.val)

theorem scalarMap_commute (Φ : Scalar n) :
    scalarMap .z (scalarMap .x Φ) = scalarMap .x (scalarMap .z Φ) := by
  funext x
  simp only [scalarMap_apply, rotateH_apply, map_smul, rotateC_commute, parity, one_smul]

theorem spinMapF_commute (X : Four → DoubletField n) :
    spinMapF .z (spinMapF .x X) = spinMapF .x (spinMapF .z X) := by
  funext i x j
  simp only [spinMapF_apply, spinMat_z, spinMat_x]
  change (if j = i.2 then X (flavour .x i) x (flipIndex j) else -X (flavour .x i) x (flipIndex j)) =
    if flipIndex j = flipIndex i.2 then X (flavour .x i) x (flipIndex j)
    else -X (flavour .x i) x (flipIndex j)
  simp only [(Function.Involutive.injective flip_twice).eq_iff]

/-- The anticommuting Pauli phases cancel against the flavour exchange.
Consequently these are commuting involutions even on the fundamental fields. -/
theorem symmetry_commute (s : World n Four) :
    symmetry .z (symmetry .x s) = symmetry .x (symmetry .z s) := by
  have hU (U : Links n) : linksMap .z (linksMap .x U) = linksMap .x (linksMap .z U) :=
    funext fun a => funext fun x => rotate_commute (U a x)
  have hE (E : Electric n) :
      electricMap .z (electricMap .x E) = electricMap .x (electricMap .z E) :=
    funext fun a => funext fun x => rotateC_commute (E a x)
  simp only [symmetry_apply, configMap_apply, momMap_apply, hU, hE, scalarMap_commute,
    spinMapF_commute]

end SeedCore.V5.LockU

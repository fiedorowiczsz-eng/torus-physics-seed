import SeedCore.V5.FaceFlux.FaceBAcceleration
import SeedCore.V5.FaceFlux.FaceBGauss
import SeedCore.V5.FaceFlux.FaceBLocal

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Lokalna pochodna źródła i pełna druga pochodna Gaussa.
Nie trzeba zakładać zgodności początkowej ani zerowania żadnego pola.
-/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {s : Side} {c : Couplings} {z : ℝ → Extended n}

def gaussAcceleration (s : Side) (U : Links n) (B : Faces n) (E : Electric n) (x : Sites n) :
    Color := ∑ a, faceAcceleration s (plaquette U a (a+1) x) (B a x) (curl s U E a x)

theorem Solves.defect_rate (hd : Solves s c z) (hu : Physical (z 0).1)
    (t : ℝ) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun v => defect s (plaquette (z v).1.1.1 a (a+1) x) ((z v).2 a x))
      (faceAcceleration s (plaquette (z t).1.1.1 a (a+1) x) ((z t).2 a x)
        (curl s (z t).1.1.1 (z t).1.2.1 a x)) t := by
  have hp (v : ℝ) : IsUnitaryMat (plaquette (z v).1.1.1 a (a+1) x) :=
    plaquette_unitary (hd.physical hu v).unitary _ _ _
  have he := ((equations_iff s c z).mpr hd).2 t
  have hB := he.2.2.2.2 a x
  have hU := (hd.physical hu t).unitary
  cases s with
  | right =>
    exact right_defect_rate hp (plaquette_right_rate (U := fun v => (z v).1.1.1)
      hU he.1 a (a+1) x) hB
  | left =>
    exact left_defect_rate hp (plaquette_left_rate (U := fun v => (z v).1.1.1)
      hU he.1 a (a+1) x) hB

theorem Solves.source_rate (hd : Solves s c z) (hu : Physical (z 0).1)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun v => source s (z v).1.1.1 (z v).2 x)
      (gaussAcceleration s (z t).1.1.1 (z t).2 (z t).1.2.1 x) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hd.defect_rate hu t a x

theorem Solves.gauss_acceleration (hd : Solves s c z) (hu : Physical (z 0).1)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (deriv (fun v => gauss (z v).1 x))
      (gaussAcceleration s (z t).1.1.1 (z t).2 (z t).1.2.1 x).val t := by
  have he : deriv (fun v => gauss (z v).1 x) =
      fun v => (source s (z v).1.1.1 (z v).2 x).val :=
    funext fun v => hd.gauss_deriv hu v x
  rw [he]
  exact color_deriv_iff.mp (hd.source_rate hu t x)

theorem gaussAcceleration_single (s : Side) (U : Links n) (B : Faces n) (E : Electric n)
    (a : Fin 3) (x : Sites n) (h : ∀ b, b ≠ a → plaquette U b (b+1) x = 1 ∧ B b x = 0) :
    gaussAcceleration s U B E x =
      faceAcceleration s (plaquette U a (a+1) x) (B a x) (curl s U E a x) := by
  rw [gaussAcceleration,Finset.sum_eq_single a]
  · intro b _ hb
    rw [(h b hb).1,(h b hb).2,faceAcceleration_flat]
  · simp

end SeedCore.V5.FaceB

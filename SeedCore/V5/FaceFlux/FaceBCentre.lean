import SeedCore.V5.FaceFlux.FaceBDefect
import SeedCore.V5.YangMills.B1YMTilt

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
Klasyfikacja po ustaleniu łączy, bez wyboru konkretnego B.
Źródło znika dla każdego niezależnego pola magnetycznego dokładnie
wtedy, gdy każda z trzech plakietek należy do centrum SU(2).
W drugą stronę wystarczy jeden z dwóch testów Pauliego.
-/

open SeedCore.V5.B1YM.Tilt

theorem central_of_tests {P : Mat2} (hp : IsSU2Mat P)
    (hx : axisX.val * P = P * axisX.val) (hz : axisZ.val * P = P * axisZ.val) :
    P = 1 ∨ P = -1 := by
  have he : P 1 1 = P 0 0 := by
    simpa [axisX,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 0 1) hx
  have h₁ : P 0 1 = -P 0 1 := by
    simpa [axisZ,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 0 1) hz
  have h₂ : -P 1 0 = P 1 0 := by
    simpa [axisZ,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 1 0) hz
  have h01 : P 0 1 = 0 := by linear_combination h₁ / 2
  have h10 : P 1 0 = 0 := by linear_combination -h₂ / 2
  have hd := hp.2.2
  rw [Matrix.det_fin_two,he,h01,zero_mul,sub_zero,← pow_two] at hd
  rcases sq_eq_one_iff.mp hd with h | h
  · left
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [h01,h10,he,h]
  · right
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [h01,h10,he,h]

theorem defect_all_iff (s : Side) {P : Mat2} (hp : IsSU2Mat P) :
    (∀ B : Color, defect s P B = 0) ↔ P = 1 ∨ P = -1 := by
  simp only [defect_zero_iff s (adjoint_unitary hp)]
  constructor
  · exact fun h => central_of_tests hp (h axisX) (h axisZ)
  · rintro (rfl | rfl) K <;> simp

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem loop_su2 {U : Links n} (hu : ∀ a x, IsSU2Mat (U a x))
    (a b : Fin 3) (x : Sites n) : IsSU2Mat (plaquette U a b x) := by
  rw [plaquette_arms]
  exact su2_mul (su2_mul (hu _ _) (hu _ _)) (su2_dagger (su2_mul (hu _ _) (hu _ _)))

def localFace (a : Fin 3) (x : Sites n) (K : Color) : Faces n :=
  fun b y => if b = a ∧ y = x then K else 0

theorem local_source (s : Side) (U : Links n) (a : Fin 3) (x : Sites n) (K : Color) :
    source s U (localFace a x K) x = defect s (plaquette U a (a+1) x) K := by
  rw [source_single s _ _ x a (by intro b hb; simp [localFace,hb])]
  simp [localFace]

theorem universal_source_iff (s : Side) {U : Links n} (hu : ∀ a x, IsSU2Mat (U a x))
    (x : Sites n) :
    (∀ B : Faces n, source s U B x = 0) ↔
      ∀ a, plaquette U a (a+1) x = 1 ∨ plaquette U a (a+1) x = -1 := by
  constructor
  · intro h a
    apply (defect_all_iff s (loop_su2 hu a (a+1) x)).mp
    intro K
    rw [← local_source]
    exact h _
  · intro h B
    exact Finset.sum_eq_zero fun a _ =>
      (defect_all_iff s (loop_su2 hu a (a+1) x)).mpr (h a) _

theorem noncentral_source (s : Side) {U : Links n} (hu : ∀ a x, IsSU2Mat (U a x))
    (a : Fin 3) (x : Sites n) (hn : ¬ (plaquette U a (a+1) x = 1 ∨ plaquette U a (a+1) x = -1)) :
    source s U (localFace a x axisX) x ≠ 0 ∨ source s U (localFace a x axisZ) x ≠ 0 := by
  have hp := loop_su2 hu a (a+1) x
  rw [local_source,local_source]
  by_contra! h
  exact hn (central_of_tests hp ((defect_zero_iff s (adjoint_unitary hp) _).mp h.1)
    ((defect_zero_iff s (adjoint_unitary hp) _).mp h.2))

end SeedCore.V5.FaceB

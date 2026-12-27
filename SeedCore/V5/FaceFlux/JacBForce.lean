import SeedCore.V5.FaceFlux.JacBFace
import SeedCore.V5.YangMills.B1YMMomentumMap

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Rzeczywista energia ½ ∑ ⟨B,B⟩ oraz siła sprzężona. Indeksy trzech
płaszczyzn są takie jak indeksy kierunków, więc do sumowania możemy użyć
tej samej metryki co dla trzech składowych pola elektrycznego. -/

variable {n : Fin 3 → ℕ}

def facePair (B D : Faces n) : ℝ := metric (B, 0) (D, 0)

def faceEnergy (B : Faces n) : ℝ := facePair B B / 2

theorem facePair_sum (B D : Faces n) :
    facePair B D = ∑ a, ∑ x, trPair (B a x).val (D a x).val := by
  simp [facePair, metric_apply, momentumForm, trPair]

theorem facePair_comm (B D : Faces n) : facePair B D = facePair D B :=
  metric_comm _ _

theorem facePair_add (B D F : Faces n) :
    facePair B (D + F) = facePair B D + facePair B F := by
  simp only [facePair_sum, Pi.add_apply, Submodule.coe_add, trPair_add, Finset.sum_add_distrib]

theorem facePair_smul (B D : Faces n) (c : ℝ) :
    facePair B (c • D) = c * facePair B D := by
  simp only [facePair_sum, Pi.smul_apply, Submodule.coe_smul, trPair_smul, ← Finset.mul_sum]

theorem facePair_single (D : Faces n) (a : Fin 3) (x : Sites n) (T : Color) :
    facePair (electricTest a x T).1 D = trPair (D a x).val T.val := by
  rw [facePair_comm]
  exact electricTest_pair (D, 0) a x T

theorem faceEnergy_rate {B : ℝ → Faces n} {V : Faces n} {t : ℝ} (hd : HasDerivAt B V t) :
    HasDerivAt (fun u => faceEnergy (B u)) (facePair (B t) V) t := by
  rw [facePair_comm]
  exact kinetic_rate (hd.prodMk (hasDerivAt_const t (0 : Scalar n)))

variable [∀ a, NeZero (n a)]

def work (r : Side) {s : Phase n} (hs : Physical s) (B : Faces n) : Mom n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => facePair B (curl r hs p.1)
      map_add' := by
        intro p q
        rw [Prod.fst_add, curl_add, facePair_add]
      map_smul' := by
        intro c p
        rw [Prod.smul_fst, curl_smul, facePair_smul, RingHom.id_apply, smul_eq_mul] }

/-- Dla B' = κ C E siła elektryczna wynosi −κ C*B.
Zerowa składowa skalarna zostanie wyprowadzona z dualności. -/
def faceForce (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s) (B : Faces n) : Mom n :=
  momentumDual.symm ((-κ) • work r hs B)

theorem faceForce_pair (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s) (B : Faces n)
    (p : Mom n) : metric (faceForce r κ hs B) p = -κ * facePair B (curl r hs p.1) := by
  change momentumDual (momentumDual.symm ((-κ) • work r hs B)) p = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem faceForce_scalar (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s) (B : Faces n) :
    (faceForce r κ hs B).2 = 0 := by
  funext x
  apply color_ext
  intro T
  rw [← scalarTest_pair, faceForce_pair]
  change -κ * facePair B (curl r hs 0) = _
  rw [curl_zero]
  simp [facePair_sum, trPair]

theorem power_balance (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s) (B : Faces n) :
    metric (faceForce r κ hs B) s.2 + facePair B (κ • curl r hs s.2.1) = 0 := by
  rw [faceForce_pair, facePair_smul]
  ring

/-- Samo znoszenie prac daje zachowanie sumy energii, mimo obstrukcji Jacobiego. -/
theorem kinetic_face_rate (r : Side) (κ : ℝ) {s : Phase n} (hs : Physical s)
    {p : ℝ → Mom n} {B : ℝ → Faces n} {t : ℝ} (hp : p t = s.2)
    (he : HasDerivAt p (faceForce r κ hs (B t)) t)
    (hb : HasDerivAt B (κ • curl r hs s.2.1) t) :
    HasDerivAt (fun u => kinetic (p u) + faceEnergy (B u)) 0 t := by
  refine ((kinetic_rate he).add (faceEnergy_rate hb)).congr_deriv ?_
  rw [hp, power_balance]

end SeedCore.V5.JacB

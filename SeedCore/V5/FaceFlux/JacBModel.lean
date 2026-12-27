import SeedCore.V5.FaceFlux.JacBCandidate
import SeedCore.V5.FaceFlux.JacBKinetic
import SeedCore.V5.FaceFlux.JacBForce

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.V5.B1YM.Tilt
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.L5_EmbeddedJRMaxwell (derivative_prod_iff)

/-! Niezależnie od testu Jacobiego sprawdzamy, że podany kandydat daje
żądane równania sektora kinetyczno-magnetycznego. Ponadto realizuje
wszystkie przesłanki testu kinetycznego. -/

variable {n : Fin 3 → ℕ}

/-- Parametr w rozróżnia samą kinetykę (0) i sumę obu energii (1). -/
def fieldHamiltonian (w : ℝ) : Obs n :=
  fun s => kinetic s.phase.2 + w * faceEnergy s.B

theorem fieldHamiltonian_zero : fieldHamiltonian (n := n) 0 = kineticEnergy := by
  funext s
  simp [fieldHamiltonian, kineticEnergy]

theorem gradMom_field (s : State n) (w : ℝ) :
    gradMom s (fieldHamiltonian w) = s.phase.2 := by
  let f : Mom n → ℝ := fun q => kinetic q + w * faceEnergy s.B
  have hd : Differentiable ℝ f := by unfold f kinetic; fun_prop
  apply momentumDual.injective
  rw [gradMom, ContinuousLinearEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro p
  have ha := affine_path_rate s.phase.2 p
  have he := (hd (s.phase.2 + (0 : ℝ) • p)).hasFDerivAt.comp_hasDerivAt 0 ha
  have hk := (kinetic_rate ha).add_const (w * faceEnergy s.B)
  have hh := he.unique hk
  simp only [zero_smul, add_zero, metric_comm p s.phase.2] at hh
  exact hh

def linkObservable (L : Links n →L[ℝ] ℝ) : Obs n := fun s => L s.phase.1.1

theorem gradMom_link (s : State n) (L : Links n →L[ℝ] ℝ) :
    gradMom s (linkObservable L) = 0 := by
  change momentumDual.symm (fderiv ℝ (fun _ : Mom n => L s.phase.1.1) s.phase.2) = 0
  rw [fderiv_const_apply, map_zero]

variable [∀ a, NeZero (n a)]

theorem horizontal_field (r : Side) (κ : ℝ) (s : State n) (p : Mom n) (w : ℝ) :
    horizontal r κ s p (fieldHamiltonian w) =
      w * facePair s.B (κ • curl r s.valid p.1) := by
  have he := faceEnergy_rate (liftCurve_rate r κ s p).2
  rw [liftCurve_zero] at he
  exact ((he.const_mul w).const_add (kinetic s.phase.2)).deriv

theorem candidate_link (r : Side) (κ : ℝ) (s : State n) (L : Links n →L[ℝ] ℝ) :
    candidate r κ (linkObservable L) (fieldHamiltonian 1) s =
      L (fun d y => linkSpeed (s.phase.1.1 d y) (s.phase.2.1 d y)) := by
  rw [candidate, gradMom_field, gradMom_link, frameBracket_zero, map_zero, add_zero,
    horizontal_field]
  have hz : facePair s.B 0 = 0 := by simp [facePair_sum, trPair]
  rw [Prod.fst_zero, curl_zero, smul_zero, hz, mul_zero, sub_zero]
  have hd := (liftCurve_rate r κ s s.phase.2).1
  rw [velocity_apply] at hd
  have hu := ((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hd).1).1
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hu).deriv

theorem candidate_faraday (r : Side) (κ : ℝ) (s : State n) (a : Fin 3)
    (x : Sites n) (T : Color) (w : ℝ) :
    candidate r κ (magnetic a x T) (fieldHamiltonian w) s =
      κ * trPair (curl r s.valid s.phase.2.1 a x).val T.val := by
  rw [candidate, gradMom_field, gradMom_magnetic, frameBracket_zero, map_zero, add_zero,
    horizontal_field, horizontal_magnetic]
  have hz : facePair s.B 0 = 0 := by simp [facePair_sum, trPair]
  rw [Prod.fst_zero, curl_zero, smul_zero, hz, mul_zero, sub_zero]

theorem candidate_force (r : Side) (κ : ℝ) (s : State n) (p : Mom n) :
    candidate r κ (electric p) (fieldHamiltonian 1) s = metric (faceForce r κ s.valid s.B) p := by
  rw [candidate, gradMom_field, gradMom_electric, horizontal_electric, horizontal_field,
    frameBracket_kinetic, faceForce_pair, facePair_smul]
  ring

theorem candidate_tangent_rest (r : Side) (κ : ℝ) :
    TangentOn (n := n) (candidate r κ) rest := by
  intro p F hF s hs
  have hh : horizontal r κ s p F = 0 := by
    have he : (fun t => F (liftCurve r κ s p t)) = fun _ => (0 : ℝ) :=
      funext fun t => hF (liftCurve r κ s p t) hs
    rw [horizontal, he]
    exact (hasDerivAt_const _ _).deriv
  unfold rest at hs
  rw [candidate, gradMom_electric, horizontal_electric, hh, hs, map_zero, _root_.zero_apply]
  ring

theorem candidate_chain_rule (r : Side) (κ : ℝ) (a : Fin 3) (x : Sites n) (T : Color) :
    KineticRule (candidate r κ) (magnetic a x T) := by
  intro s
  let v := faceForce r (-κ) s.valid (electricTest a x T).1
  have hv (p : Mom n) : metric v p = κ * trPair (curl r s.valid p.1 a x).val T.val := by
    unfold v
    rw [faceForce_pair, neg_neg, facePair_single]
  refine ⟨v, ?_, ?_⟩
  · rw [← fieldHamiltonian_zero, candidate_faraday, hv]
  · intro p
    rw [candidate_mixed_value, hv]

theorem candidate_kinetic (r : Side) (κ : ℝ) (a : Fin 3) (x : Sites n) (T : Color) :
    KineticFaraday (candidate r κ) r κ a x T := by
  intro s
  rw [← fieldHamiltonian_zero, candidate_faraday]

theorem candidate_rays (r : Side) (κ : ℝ) (a : Fin 3) (x : Sites n) (T : Color) :
    ContinuousRays (candidate r κ) (magnetic a x T) := by
  intro s p _
  simp only [candidate_mixed_value]
  change ContinuousAt (fun _ : ℝ => κ * trPair (curl r s.valid p.1 a x).val T.val) 0
  exact continuousAt_const

end SeedCore.V5.JacB

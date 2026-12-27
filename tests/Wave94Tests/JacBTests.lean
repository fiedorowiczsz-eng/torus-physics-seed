import SeedCore.V5.FaceFlux.JacBLink
import SeedCore.V5.FaceFlux.JacBFace
import SeedCore.V5.FaceFlux.JacBJacobi
import SeedCore.V5.FaceFlux.JacBKinetic
import SeedCore.V5.FaceFlux.JacBCandidate
import SeedCore.V5.FaceFlux.JacBForce
import SeedCore.V5.FaceFlux.JacBModel
import SeedCore.V5.FaceFlux.JacBBalance
import SeedCore.V5.FaceFlux.JacBOrbit
import SeedCore.V5.FaceFlux.JacBSystem
import SeedCore.V5.FaceFlux.JacBCounterterm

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
open Filter Topology

/-! Testy na torusie 2×2×2 oraz sprawdzenie ograniczenia argumentu
na torusie 1×1×1. Konwencja fizyczna: κ = −1. -/

namespace Tests

abbrev cube : Fin 3 → ℕ := fun _ => 2
abbrev point : Fin 3 → ℕ := fun _ => 1

def flat (n : Fin 3 → ℕ) (B : Faces n) : State n :=
  ⟨(((fun _ _ => 1), 0, 0), 0), by intro _ _; simp [IsSU2Mat], B⟩

theorem cube_nonrepeating (r : Side) (x : Sites cube) : after (crossDir r 0) x ≠ x :=
  after_ne (show 1 < cube (crossDir r 0) from (by decide : 1 < 2)) x

theorem right_defect :
    jacobiator (candidate .rightMC (-1)) (magnetic 0 0 transverse)
      (atom .rightMC 0 0 axisX) (atom .rightMC 0 0 axisZ) (flat cube 0) = -4 := by
  rw [candidate_jacobiator _ _ (cube_nonrepeating .rightMC 0)]
  norm_num [orientation]

theorem left_defect :
    jacobiator (candidate .leftMC (-1)) (magnetic 0 0 transverse)
      (atom .leftMC 0 0 axisX) (atom .leftMC 0 0 axisZ) (flat cube 0) = 4 := by
  rw [candidate_jacobiator _ _ (cube_nonrepeating .leftMC 0)]
  norm_num [orientation]

theorem uncoupled_triple (r : Side) (s : State cube) :
    jacobiator (candidate r 0) (magnetic 0 0 transverse)
      (atom r 0 0 axisX) (atom r 0 0 axisZ) s = 0 := by
  rw [candidate_jacobiator _ _ (cube_nonrepeating r 0), zero_mul]

theorem actual_electric_bracket :
    candidate .rightMC (-1) (atom .rightMC 0 0 axisX) (atom .rightMC 0 0 axisZ)
      (setMom (flat cube 0) (electricTest 0 0 transverse)) = 4 := by
  have he := candidate_canonical .rightMC (-1) 0 0 axisX axisZ
    (setMom (flat cube 0) (electricTest 0 0 transverse))
  rw [canonical_electric, momentum_atom] at he
  refine he.trans ?_
  simp only [setMom, electricTest, ite_true]
  exact transverse_norm

theorem field_faraday :
    candidate .rightMC (-1) (magnetic 0 0 transverse) (fieldHamiltonian 1)
      (setMom (flat cube 0) (electricTest 0 0 transverse)) = -4 := by
  let s := setMom (flat cube 0) (electricTest 0 0 transverse)
  rw [candidate_faraday]
  change -1 * trPair
    (curl .rightMC s.valid (electricTest (edge .rightMC 0) 0 transverse).1 0 0).val
      transverse.val = -4
  rw [curl_edge _ _ _ _ (cube_nonrepeating .rightMC 0), orientation, one_smul, transverse_norm]
  norm_num

theorem field_force :
    candidate .rightMC (-1) (electric (electricTest 0 0 axisX)) (fieldHamiltonian 1)
      (flat cube (singleFace 0)) = 1 := by
  let s := flat cube (singleFace 0)
  rw [candidate_force, faceForce_pair]
  change -(-1 : ℝ) * facePair (electricTest 0 (0 : Sites cube) axisX).1
    (curl .rightMC s.valid (electricTest (edge .rightMC 0) 0 axisX).1) = 1
  rw [facePair_single, curl_edge _ _ _ _ (cube_nonrepeating .rightMC 0), orientation, one_smul]
  norm_num [trPair, axisX_sq, Matrix.trace_fin_two]

theorem kinetic_only_defect (r : Side) :
    jacobiator (candidate r (-1)) (magnetic 0 0 transverse)
      (atom r 0 0 axisX) (atom r 0 0 axisZ) (flat cube 0) ≠ 0 :=
  no_kinetic_poisson (by norm_num : (-1 : ℝ) ≠ 0) (show 1 < cube (crossDir r 0) from (by decide : 1 < 2))
    (candidate_canonical _ _) (fun _ _ _ _ _ => candidate_skew _ _ _ _ _)
    (candidate_tangent_rest _ _) (candidate_chain_rule _ _ _ _ _) (candidate_kinetic _ _ _ _ _)
    (candidate_rays _ _ _ _ _) _ rfl

/-- Przy powtórzeniu łącza w płaskim stanie dwie wariacje się znoszą.
Nie wolno wstawić tu odpowiedzi stałej z twierdzenia curl_edge. -/
theorem repeated_flat_edge (r : Side) (A : Color) :
    curl r (flat point 0).valid (electricTest (edge r 0) 0 A).1 0 0 = 0 := by
  have h0 : after 0 (0 : Sites point) = 0 := Subsingleton.elim _ _
  have h1 : after 1 (0 : Sites point) = 0 := Subsingleton.elim _ _
  apply Subtype.ext
  rw [curl_val, loopVelocity, show (0 : Fin 3) + 1 = 1 from rfl, h0, h1]
  cases r <;> simp [flat, faceVariation, electricTest, edge, mc]

theorem noncommuting_face :
    plaquette (tilted cube) 0 1 0 * (singleFace (0 : Sites cube) 0 0).val ≠
      (singleFace (0 : Sites cube) 0 0).val * plaquette (tilted cube) 0 1 0 := by
  simpa [singleFace, electricTest] using tilted_noncommuting (0 : Sites cube)

def vacuum : Phase cube := ((tilted cube, 0, 0), 0)

theorem vacuum_physical : Physical vacuum := tilted_su2

theorem vacuum_gauss : GaussLaw vacuum := by
  intro x
  simp [gauss, vacuum, covDivE, bracket, vacuum_charge]

theorem vacuum_gauss_rate (c : Couplings) :
    omega vacuum (coupled c .rightMC (-1) vacuum_physical (singleFace 0))
      (gaugeGenerator vacuum_physical (localProbe 0)) = 2 := by
  rw [coupled_gauss, orbit_signal _ vacuum_physical rfl]
  norm_num [orientation]

/-- Konkretna niezerowa poprawka R(B)(x)=B₀₁(x). -/
theorem shifted_failure (c : Couplings) (r : Side) :
    ∃ (s : Phase cube) (hs : Physical s),
      correctedLaw (fun w => w.2 0) s (singleFace 0) ∧
      ∃ z b, InitialRate c r (-1) hs (singleFace 0) z b ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), corrected (fun w => w.2 0) (z t) (b t) 0 ≠ 0 := by
  have hr : DifferentiableAt ℝ (fun B : Faces cube => B 0) (singleFace 0) := by fun_prop
  obtain ⟨s, hs, _, _, _, hl, ⟨z, b, hi⟩, h⟩ :=
    no_B_counterterm c r (by norm_num : (-1 : ℝ) ≠ 0) _ _ hr
  exact ⟨s, hs, hl, z, b, hi, h z b hi⟩

end Tests

end SeedCore.V5.JacB

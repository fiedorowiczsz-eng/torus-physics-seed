import SeedCore.V5.FaceFlux.JacBForce
import SeedCore.V5.FaceFlux.JacBLink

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
open SeedCore.L5_JRCurrent (turn)

/-! Wzdłuż orbity cechowania każda plakietka zmienia się
przez sprzężenie w swoim punkcie bazowym. Różniczkujemy tożsamość SEED
na rzeczywistych krzywych, po czym liczymy pracę dla jednego pola B.
Test wystarcza do wykluczenia zachowania poprawionego więzu. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem loop_orbit {s : Phase n} (hs : Physical s) (K : Scalar n) (a : Fin 3) (x : Sites n) :
    loopVelocity s.1.1 (orbitMom s.1 hs.unitary K).1 a x =
      linkSpeed (plaquette s.1.1 a (a+1) x)
        (adj (adjoint_unitary (loop_su2 hs a x)) (K x) - K x) := by
  choose Γ he hu hd using fun y => generator_curve (K y)
  let g : ℝ → GaugeField n 2 := fun t y => Γ y t
  let U : ℝ → Links n := fun t => nonAbelianGaugeTransform (g t) s.1.1
  have h0 : U 0 = s.1.1 := by
    funext d y
    simp [U, nonAbelianGaugeTransform, g, he]
  have hv (d : Fin 3) (y : Sites n) :
      HasDerivAt (fun t => U t d y)
        (linkSpeed (U 0 d y) ((orbitMom s.1 hs.unitary K).1 d y)) 0 := by
    rw [h0]
    exact orbit_link_rate (he y) (he (after d y)) (hd y) (hd (after d y)) (hs.unitary d y)
  have hc : (fun t => plaquette (U t) a (a+1) x) =
      fun t => Γ x t * plaquette s.1.1 a (a+1) x * (Γ x t)ᴴ :=
    funext fun t => plaquette_gauge_covariant (g t) (fun y => adjoint_unitary (hu y t))
      s.1.1 a (a+1) x
  have hl := loop_rate hv a x
  rw [hc, h0] at hl
  exact hl.unique (orbit_link_rate (he x) (he x) (hd x) (hd x)
    (adjoint_unitary (loop_su2 hs a x)))

theorem orbit_right {s : Phase n} (hs : Physical s) (K : Scalar n) (a : Fin 3) (x : Sites n) :
    curl .rightMC hs (orbitMom s.1 hs.unitary K).1 a x =
      adj (adjoint_unitary (loop_su2 hs a x)) (K x) - K x := by
  apply Subtype.ext
  rw [curl_val, loop_orbit hs K a x, mc, linkSpeed, Matrix.smul_mul, Matrix.mul_assoc,
    (loop_su2 hs a x).2.1, Matrix.mul_one, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]

theorem orbit_left {s : Phase n} (hs : Physical s) (K : Scalar n) (a : Fin 3) (x : Sites n) :
    curl .leftMC hs (orbitMom s.1 hs.unitary K).1 a x =
      K x - adj (isUnitaryMat_conjTranspose (adjoint_unitary (loop_su2 hs a x))) (K x) := by
  apply Subtype.ext
  rw [curl_val, loop_orbit hs K a x, mc, linkSpeed, Matrix.mul_smul, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]
  simp only [Submodule.coe_sub, adj, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc _ (plaquette _ _ _ _)ᴴ,
    (loop_su2 hs a x).1, Matrix.mul_one, ← Matrix.mul_assoc, (loop_su2 hs a x).1,
    Matrix.one_mul, Matrix.mul_assoc]

/-- Holonomia P₀₁ = −iσ₃ na torusie o dowolnych dodatnich okresach. -/
def tilted (n : Fin 3 → ℕ) : Links n := links n (Real.pi / 4)

omit [∀ a, NeZero (n a)] in
theorem tilted_su2 (d : Fin 3) (y : Sites n) : IsSU2Mat (tilted n d y) :=
  links_su2 n (Real.pi / 4) d y

theorem tilted_loop (x : Sites n) : plaquette (tilted n) 0 1 x = (-Complex.I) • axisZ.val := by
  rw [tilted, loop01, show Real.pi/4 + Real.pi/4 = Real.pi/2 by ring]
  simp [zLink, turn, Real.cos_pi_div_two, Real.sin_pi_div_two]

private theorem tilted_flip {P : Mat2} (hu : IsUnitaryMat P)
    (ha : P * axisX.val = -(axisX.val * P)) : adj hu axisX = -axisX := by
  apply Subtype.ext
  change P * axisX.val * Pᴴ = -axisX.val
  rw [ha, neg_mul, Matrix.mul_assoc, hu.2, Matrix.mul_one]

theorem tilted_anti (x : Sites n) :
    plaquette (tilted n) 0 1 x * axisX.val = -(axisX.val * plaquette (tilted n) 0 1 x) := by
  rw [tilted_loop, Matrix.smul_mul, Matrix.mul_smul, axes_anti, smul_neg, neg_neg]

theorem tilted_noncommuting (x : Sites n) :
    plaquette (tilted n) 0 1 x * axisX.val ≠ axisX.val * plaquette (tilted n) 0 1 x := by
  have hu := adjoint_unitary (loop_su2 (U := tilted n) tilted_su2 0 x)
  change IsUnitaryMat (plaquette (tilted n) 0 1 x) at hu
  intro hc
  have h := tilted_flip hu (tilted_anti x)
  have he : adj hu axisX = axisX := by
    apply Subtype.ext
    change plaquette (tilted n) 0 1 x * axisX.val * (plaquette (tilted n) 0 1 x)ᴴ = _
    rw [hc, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  rw [he] at h
  have hh := congrArg (fun A : Color => (A.val 0 1).re) h
  norm_num [axisX] at hh

def localProbe (x : Sites n) : Scalar n := fun y => if y = x then axisX else 0
def singleFace (x : Sites n) : Faces n := (electricTest 0 x axisX).1

theorem orbit_signal (r : Side) {s : Phase n} (hs : Physical s) (hu : s.1.1 = tilted n)
    (x : Sites n) :
    facePair (singleFace x) (curl r hs (orbitMom s.1 hs.unitary (localProbe x)).1) =
      orientation r * (-2) := by
  have hp := adjoint_unitary (loop_su2 hs 0 x)
  change IsUnitaryMat (plaquette s.1.1 0 1 x) at hp
  have ha : plaquette s.1.1 0 1 x * axisX.val = -(axisX.val * plaquette s.1.1 0 1 x) := by
    rw [hu]
    exact tilted_anti x
  have had : (plaquette s.1.1 0 1 x)ᴴ * axisX.val = -(axisX.val * (plaquette s.1.1 0 1 x)ᴴ) := by
    have hh := congrArg Matrix.conjTranspose ha
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      herm] at hh
    rw [hh, neg_neg]
  have hk : localProbe x x = axisX := by simp [localProbe]
  rw [singleFace, facePair_single]
  cases r with
  | rightMC =>
    rw [orbit_right, hk, tilted_flip hp ha]
    norm_num [orientation, trPair, axisX, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  | leftMC =>
    rw [orbit_left, hk, tilted_flip (isUnitaryMat_conjTranspose hp) had]
    norm_num [orientation, trPair, axisX, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

end SeedCore.V5.JacB

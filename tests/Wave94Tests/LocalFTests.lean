import SeedCore.V5.Unification.LocalFMatter
import SeedCore.V5.Unification.LocalF

/-!
Two homogeneous spinors of equal norm with opposite charges and signed Yukawa
couplings. These tests keep the real link arbitrary and include a nonzero phase,
a non-unit weight and a nonzero Wilson parameter. The test torus can have a
single site in any direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.V5.B1YM SeedCore.V5.Product
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LocalF

namespace Checks

def north : Color := fromSeed (1, 0)

def spinor (z : ℂ) : IsoSpinor :=
  fun j => if j = 0 then ((1, 0), (z, 0)) else 0

theorem north_inner (z : ℂ) (F : DiracSpinor → DiracSpinor) :
    jrInner (spinor z) (isoActSpinor north.val (onSpin F (spinor z))) =
      diracInner ((1, 0), (z, 0)) (F ((1, 0), (z, 0))) := by
  simp [jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
    north, fromSeed, blochHiggs_explicit, onSpin, spinor]

theorem scalar_probe (z : ℂ) (y : ℝ) :
    sourceY .scalar y (spinor z) north = y * (2 * z.re) := by
  rw [sourceY, north_inner]
  simp [massOp, betaSpin, diracInner, pairInner, two_mul]

theorem chiral_probe (z : ℂ) (y : ℝ) :
    sourceY .chiral y (spinor z) north = y * (2 * z.im) := by
  rw [sourceY, north_inner]
  simp [massOp, axial, diracInner, pairInner, Complex.mul_re, two_mul]

/-- Direct matrix evaluation. The term odd in the phase tests the conjugation. -/
theorem bond_probe (z c : ℂ) (r : ℝ) :
    (Complex.I * jrBond r 2 (north.val * (star c • (1 : Mat2))) (spinor z) (spinor z)).re =
      c.re * (1 - z.re ^ 2 - z.im ^ 2) - 2 * r * c.im * z.re := by
  rw [Matrix.mul_smul, Matrix.mul_one, jrBond, actSpinor_smul, jrInner_smul, north_inner]
  simp [hop, pauli, linearStep, diracInner, pairInner, Complex.mul_re, Complex.mul_im]
  ring

def pairModel (b : Mode) : Model (Fin 2) :=
  ⟨⟨0, 1, 2, 1, 1, by norm_num⟩, b, (fun i => if i = 0 then 1 else -1),
    (fun i => if i = 0 then 1 else -1), 3 / 2, by norm_num⟩

def amplitude (i : Fin 2) : ℂ := if i = 0 then 1 + 2 * Complex.I else 2 + Complex.I

variable {n : Fin 3 → ℕ}

def sample (A : LinkArray n) : Config n (Fin 2) :=
  ((fun _ _ => 1, 0), A, fun i _ => spinor (amplitude i))

variable [∀ a, NeZero (n a)]

theorem colour_sample (b : Mode) (A : LinkArray n) (x : Sites n) :
    colourRHS (pairModel b) (sample A) 2 x north =
      -12 * Real.cos (A 2 x) + 3 * Real.sin (A 2 x) := by
  have hm : magneticForce (sample A).1.1 2 x north = 0 :=
    magnetic_flat (fun _ _ => rfl) 2 x north
  have hl : linkResponse (sample A).1.1 (sample A).1.2 2 x north = 0 := by
    simp [sample, linkResponse, covariantDiff, trPair]
  rw [colourRHS, hm, hl]
  simp only [Fin.sum_univ_two, jrCurrent_eval, linksAt, parallelLink, sample, bond_probe]
  norm_num [pairModel, amplitude, gridLink, fourierPhase_eq, rot, Complex.mul_re, Complex.mul_im]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
  ring

theorem higgs_sample (A : LinkArray n) (x : Sites n) :
    phiRHS (pairModel .scalar) (sample A) x north = 6 ∧
    phiRHS (pairModel .chiral) (sample A) x north = -6 := by
  norm_num [phiRHS, sample, adjointLaplacian, covariantDiff, trPair, Fin.sum_univ_two,
    pairModel, Model.y, amplitude, scalar_probe, chiral_probe, Complex.mul_re, Complex.mul_im]

/-- Same nonzero link response in both modes. Reversing the phase changes its sign. -/
theorem quarter_turn (b : Mode) (x : Sites n) :
    colourRHS (pairModel b) (sample (fun _ _ => Real.pi / 2)) 2 x north = 3 ∧
    colourRHS (pairModel b) (sample (fun _ _ => -(Real.pi / 2))) 2 x north = -3 := by
  norm_num [colour_sample]

/-- Coinciding energy values at zero Higgs field do not identify the two sources. -/
theorem equal_energy_distinct_higgs (A : LinkArray n) (x : Sites n) :
    vEnergy (pairModel .scalar) (sample A) = vEnergy (pairModel .chiral) (sample A) ∧
    phiRHS (pairModel .scalar) (sample A) x north ≠
      phiRHS (pairModel .chiral) (sample A) x north := by
  constructor
  · have hz (b : Mode) (y : ℝ) (X : IsoSpinor) : sourceY b y X 0 = 0 :=
      map_zero (sourceForm b y X)
    simp only [vEnergy, matterTerm_decomp _ _ _ 0, sample, Pi.zero_apply, hz,
      Finset.sum_const_zero, add_zero]
    rfl
  · rw [(higgs_sample A x).1, (higgs_sample A x).2]
    norm_num

/-- Check the two derivatives of the full potential without requiring global smoothness. -/
theorem directional_sample (b : Mode) (A : LinkArray n) (x : Sites n) :
    HasDerivAt (fun t => vEnergy (pairModel b)
      (vary (sample A) (linkCurve (bare (sample A)) 2 x north t)))
      (-12 * Real.cos (A 2 x) + 3 * Real.sin (A 2 x)) 0 ∧
    HasDerivAt (fun t => vEnergy (pairModel b)
      (vary (sample A) (scalarCurve (bare (sample A)) x north t)))
      (-(if b = .scalar then 6 else -6)) 0 := by
  let w := sample A
  let d := pairModel b
  constructor
  · rw [← colour_sample b A x]
    have hb := ((magnetic_force_rate (bare w) 2 x north).add
      (spatial_link_rate (bare w) 2 x north)).add_const (quartic d.c w.1.2)
    have hm := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      matterTerm_link_rate d w i 2 x north
    exact hb.add (hm.const_mul d.weight)
  · have hh : phiRHS (pairModel b) (sample A) x north = (if b = .scalar then 6 else -6) := by
      cases b
      · exact (higgs_sample A x).2
      · exact (higgs_sample A x).1
    rw [← hh]
    have hm := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      matterTerm_scalar_rate d w i x north
    refine ((scalar_bosonic_rate d.c (bare w) x north).add
      (hm.const_mul d.weight)).congr_deriv ?_
    simp only [phiRHS, d, w, bare, sub_eq_add_neg, neg_add, neg_neg]

/-- Exercise the force pairing of the full unified potential in both directions. -/
theorem paired_sample (b : Mode) (A : LinkArray n) (x : Sites n)
    (hV : DifferentiableAt ℝ (vEnergy (pairModel b)) (sample A)) :
    trPair ((forceU (pairModel b) (sample A)).1 2 x).val north.val =
      -12 * Real.cos (A 2 x) + 3 * Real.sin (A 2 x) ∧
    trPair ((forceU (pairModel b) (sample A)).2 x).val north.val =
      (if b = .scalar then 6 else -6) := by
  rw [forceU_colour _ _ hV, forceU_phi _ _ hV]
  refine ⟨colour_sample b A x, ?_⟩
  cases b
  · exact (higgs_sample A x).2
  · exact (higgs_sample A x).1

end Checks
end SeedCore.V5.LocalF

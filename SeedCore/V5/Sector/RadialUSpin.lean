import SeedCore.V5.Sector.RadialUCopy

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! On identity colour links the two covariant finite differences and the
two Wilson neighbours reduce exactly to the v4 scalar transports. -/

variable {n : Fin 3 → ℕ}

theorem scalar_act_pair (z : ℂ) (X : Fin 2 → SeedPair) (i : Fin 2) :
    isoActPair (z • (1 : Mat2)) X i = z • X i := by
  fin_cases i <;> apply Prod.ext <;> simp [isoActPair, Fin.sum_univ_two]

theorem onsite_copy (b : Mode) (g s : ℝ) (j : Fin 2) (p : DiracSpinor) :
    onsiteY b (g * pol j) (s • fromSeed pole) (copySpin j p) =
      copySpin j (((g * s : ℝ) : ℂ) • massOp b p) := by
  rw [onsiteY, copySpin_onSpin (massOp_linear b), Submodule.coe_smul,
    ← Complex.coe_smul, actSpinor_smul, pole_copy, copySpin_smul]
  simp only [smul_smul, ← Complex.ofReal_mul]
  have hs : g * pol j * (s * pol j) = g * s := by
    calc
      _ = g * s * (pol j * pol j) := by ring
      _ = _ := by rw [pol_square, mul_one]
  rw [hs]

variable [∀ a, NeZero (n a)]

theorem jr_zero_diagonal (m r e : ℝ) (A : LinkArray n) (Φ : Scalar n)
    (X : DoubletField n) (x : Sites n) (i : Fin 2) :
    jrDiracH m r 0 (parallelLink e (fun _ _ => 1) A) (asMatrices Φ) X x i =
      diracWilsonH m r e A (fun y => X y i) x := by
  simp only [jrDiracH, jrWeylKin, jrCovDiff, jrWilsonLap, parallelLink,
    diracWilsonH, massWilsonOp, weylKin, covDiff, wilsonLap, scalar_act_pair,
    conjTranspose_smul, conjTranspose_one, star_star, one_div, Complex.ofReal_zero,
    neg_zero, zero_mul, zero_smul, add_zero, add_assoc]

theorem jr_zero_copy (m r e : ℝ) (A : LinkArray n) (Φ : Scalar n)
    (j : Fin 2) (P : DiracField n) (x : Sites n) :
    jrDiracH m r 0 (parallelLink e (fun _ _ => 1) A) (asMatrices Φ) (copyField j P) x =
      copySpin j (diracWilsonH m r e A P x) := by
  funext k
  rw [jr_zero_diagonal]
  by_cases hk : k = j
  · subst k
    simp only [copyField, copySpin_here]
  · have hz : (fun y => copyField j P y k) = 0 := by
      funext y
      simp only [copyField, copySpin, ite_eq_right hk, Pi.zero_apply]
    rw [hz, dw_zero_input]
    simp [copySpin, hk]

theorem op_copy (b : Mode) (m r g e : ℝ) (A : LinkArray n) (φ : Sites n → ℝ)
    (j : Fin 2) (P : DiracField n) (x : Sites n) :
    op b m r (g * pol j) (parallelLink e (fun _ _ => 1) A) (radialField φ)
      (copyField j P) x = copySpin j (radialDW b m r g e A φ P x) := by
  rw [op, Pi.add_apply, jr_zero_copy, radialDW, copySpin_add]
  exact congrArg (_ + ·) (onsite_copy b g (φ x) j (P x))

variable (c : Couplings) (b : Mode) (q : ℝ)
  (P D : DiracField n) (A E : LinkArray n) (φ πh : Sites n → ℝ)

theorem spinH_P (j : Fin 2) (x : Sites n) :
    spinH (quartet c b q) (lock P D A E φ πh).1 (0,j) x =
      copySpin j (radialDW b c.m c.r c.gY (-q) A φ P x) := by
  have hQ : (quartet c b q).Q (0,j) = -q := by simp [quartet, pol]
  have hy : (quartet c b q).y (0,j) = c.gY * pol j := by simp [Model.y, quartet, pol]
  rw [spinH, linksAt, hQ, hy]
  exact op_copy b c.m c.r c.gY (-q) A φ j P x

theorem spinH_D (j : Fin 2) (x : Sites n) :
    spinH (quartet c b q) (lock P D A E φ πh).1 (1,j) x =
      copySpin j (radialDW b c.m c.r (-c.gY) q A φ D x) := by
  have hQ : (quartet c b q).Q (1,j) = q := by simp [quartet, pol]
  have hy : (quartet c b q).y (1,j) = -c.gY * pol j := by
    simp [Model.y, quartet, pol]
  rw [spinH, linksAt, hQ, hy]
  exact op_copy b c.m c.r (-c.gY) q A φ j D x

end SeedCore.V5.RadialU

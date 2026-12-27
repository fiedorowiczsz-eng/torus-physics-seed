import SeedCore.V5.Sector.RadialUSources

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

/-! Radial bosonic identities. The link response vanishes even for a
nonconstant profile: the colours at the two ends commute. -/

variable {n : Fin 3 → ℕ}

theorem one_unitary : IsUnitaryMat (1 : Mat2) := by
  constructor <;> simp

theorem lock_valid (P D : DiracField n) (A E : LinkArray n) (φ πh : Sites n → ℝ) :
    valid (lock P D A E φ πh) := by
  intro a x
  exact ⟨one_unitary.1, one_unitary.2, Matrix.det_one⟩

theorem aligned_bracket (s t : ℝ) :
    (bracket (s • fromSeed pole) (t • fromSeed pole)).val = 0 := by
  simp only [bracket, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm s t, sub_self, smul_zero]

theorem radial_pair (φ : Sites n → ℝ) (x : Sites n) (K : Color) :
    trPair (radialField φ x).val K.val = φ x * trPair (fromSeed pole).val K.val :=
  trPair_smul_left _ _ _

theorem radial_sq (φ : Sites n → ℝ) (x : Sites n) :
    trPair (radialField φ x).val (radialField φ x).val = (φ x) ^ 2 := by
  rw [radial_pair, radialField, Submodule.coe_smul, trPair_smul, pole_pair, mul_one, sq]

variable [∀ a, NeZero (n a)]

theorem radial_link_response (φ : Sites n → ℝ) (a : Fin 3) (x : Sites n) (K : Color) :
    linkResponse (fun _ _ => 1) (radialField φ) a x K = 0 := by
  rw [linkResponse_eq (fun _ _ => 1) (radialField φ) a x K one_unitary]
  have h (C : Color) : adj one_unitary C = C := by
    apply Subtype.ext
    simp [adj]
  rw [h]
  simp [radialField, aligned_bracket, trPair]

theorem radial_laplacian (φ : Sites n → ℝ) (x : Sites n) :
    adjointLaplacian (fun _ _ => 1) (radialField φ) x =
      lap φ x • (fromSeed pole).val := by
  rw [laplacian_neighbors _ _ (fun _ _ => one_unitary), lap, Finset.sum_smul]
  simp only [radialField, Submodule.coe_smul, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, add_smul, sub_smul]

variable (c : Couplings) (b : Mode) (q : ℝ)
  (P D : DiracField n) (A E : LinkArray n) (φ πh : Sites n → ℝ)

theorem colourRHS_lock (a : Fin 3) (x : Sites n) (K : Color) :
    colourRHS (quartet c b q) (lock P D A E φ πh).1 a x K = 0 := by
  change magneticForce (fun _ _ => 1) a x K +
    linkResponse (fun _ _ => 1) (radialField φ) a x K +
    (quartet c b q).weight * ∑ i, jrCurrent K.val c.r
      (linksAt (quartet c b q) (lock P D A E φ πh).1 i) (lockSpin P D i) a x = 0
  rw [magnetic_flat (U := (fun _ _ => 1 : Links n)) (fun _ _ => rfl),
    radial_link_response, colour_current_lock]
  simp

theorem phiRHS_lock (x : Sites n) (K : Color) :
    phiRHS (quartet c b q) (lock P D A E φ πh).1 x K =
      kg c b P D φ x * trPair (fromSeed pole).val K.val := by
  change trPair (adjointLaplacian (fun _ _ => 1) (radialField φ) x) K.val -
    4 * c.lam * (trPair (radialField φ x).val (radialField φ x).val - c.v ^ 2) *
      trPair (radialField φ x).val K.val -
    (quartet c b q).weight * ∑ i, sourceY b ((quartet c b q).y i)
      (lockSpin P D i x) K = _
  rw [radial_laplacian, trPair_smul_left, radial_sq, radial_pair, source_lock, kg, slope]
  ring

theorem gaussSU_lock (x : Sites n) :
    gaussSU (quartet c b q) (lock P D A E φ πh) x = 0 := by
  simp only [gaussSU, lock, charges_lock, radialField, aligned_bracket, covDivE]
  simp

theorem gaussR_lock (x : Sites n) :
    gaussR (quartet c b q) (lock P D A E φ πh) x = twoSpeciesGauss q D P E x := by
  rw [gaussR, sum_four]
  simp only [lock, lockSpin_P, lockSpin_D, copyField, copySpin_density, quartet,
    twoSpeciesGauss]
  norm_num [pol]
  ring

/-- Both Gauss constraints reduce to the v4 two-species Gauss law at zero background. -/
theorem law_lock_iff :
    Law (quartet c b q) (lock P D A E φ πh) ↔ twoSpeciesGauss q D P E = 0 := by
  constructor
  · intro h
    funext x
    exact (gaussR_lock c b q P D A E φ πh x).symm.trans (h.2 x)
  · intro h
    refine ⟨gaussSU_lock c b q P D A E φ πh, fun x => ?_⟩
    exact (gaussR_lock c b q P D A E φ πh x).trans (congrFun h x)

theorem law_jr_iff {u : SeedPair} (hu : normSq u = 1) :
    Law (quartet c b q) (lock P D A E φ πh) ↔
      jrGauss u q 0 (join u P D, A, E) = 0 := by
  have he : jrGauss u q 0 (join u P D, A, E) = twoSpeciesGauss q D P E := by
    funext x
    simp only [jrGauss, Pi.zero_apply, mul_zero, sub_zero, join, jrChargeDensity_mix hu,
      twoSpeciesGauss]
  rw [law_lock_iff, he]

end SeedCore.V5.RadialU

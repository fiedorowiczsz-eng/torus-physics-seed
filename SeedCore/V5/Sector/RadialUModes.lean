import SeedCore.V5.Sector.RadialUBoson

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

/-! Explicit spinors of equal density. The polarization σ is real and
theorems about its eigenvalue assume σ² = 1. The two orthogonal spin
directions keep the electric Gauss law independent of the two signs. -/

def lower : SeedPair := (0,1)

def chirality : Mode → ℂ
  | .chiral => Complex.I
  | .scalar => 1

def basisSpin (b : Mode) (σ : ℝ) (u : SeedPair) : DiracSpinor :=
  (u, ((σ : ℂ) * chirality b) • u)

def wave (b : Mode) (σ : ℝ) (u : SeedPair) (θ : ℝ) : DiracSpinor :=
  rot (-θ) • basisSpin b σ u

theorem lower_unit : normSq lower = 1 := by simp [lower, normSq]

theorem unit_chirality (b : Mode) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    star ((σ : ℂ) * chirality b) * ((σ : ℂ) * chirality b) = 1 := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> cases b <;>
    simp [chirality, Complex.I_mul_I]

theorem basis_eigen (b : Mode) {σ : ℝ} (hσ : σ ^ 2 = 1) (u : SeedPair) :
    massOp b (basisSpin b σ u) = (σ : ℂ) • basisSpin b σ u := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> cases b <;>
    apply Prod.ext <;> simp [massOp, basisSpin, axial, betaSpin, chirality,
      smul_smul, Complex.I_mul_I]

theorem wave_eigen (b : Mode) {σ : ℝ} (hσ : σ ^ 2 = 1) (u : SeedPair) (θ : ℝ) :
    massOp b (wave b σ u θ) = (σ : ℂ) • wave b σ u θ := by
  have hh (z : ℂ) (p : DiracSpinor) : massOp b (z • p) = z • massOp b p := by
    simpa only [zero_smul, add_zero] using massOp_linear b z 0 p p
  rw [wave, hh, basis_eigen b hσ, smul_comm]

theorem wave_right (b : Mode) (σ : ℝ) (u : SeedPair) (θ : ℝ) :
    (wave b σ u θ).2 = ((σ : ℂ) * chirality b) • (wave b σ u θ).1 := by
  simp only [wave, basisSpin, Prod.smul_fst, Prod.smul_snd]
  rw [smul_comm]

theorem wave_orthogonal (b : Mode) (σ τ θ η : ℝ) :
    diracInner (wave b σ pole θ) (wave b τ lower η) = 0 := by
  simp [wave, basisSpin, pole, lower, diracInner, pairInner]

theorem wave_density (b : Mode) {σ : ℝ} (hσ : σ ^ 2 = 1) {u : SeedPair}
    (hu : normSq u = 1) (θ : ℝ) :
    diracDensity (wave b σ u θ) = 2 := by
  apply Complex.ofReal_injective
  rw [← diracInner_self, diracInner, wave_right, pairInner_smul_left, pairInner_smul_right,
    ← mul_assoc, unit_chirality b hσ, one_mul]
  change pairInner (rot (-θ) • u) (rot (-θ) • u) +
    pairInner (rot (-θ) • u) (rot (-θ) • u) = _
  rw [pairInner_smul_left, pairInner_smul_right, ← mul_assoc, rot_star_mul_self,
    pairInner_self, hu]
  norm_num

theorem wave_moment (b : Mode) {σ : ℝ} (hσ : σ ^ 2 = 1) {u : SeedPair}
    (hu : normSq u = 1) (θ : ℝ) :
    moment b (wave b σ u θ) = σ * 2 := by
  have h (p : DiracSpinor) : diracInner p ((σ : ℂ) • p) = (σ : ℂ) * diracInner p p := by
    simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
  rw [moment, wave_eigen b hσ, h, diracInner_self, wave_density b hσ hu,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem wave_source (c : Couplings) (b : Mode) {σ τ : ℝ} (hσ : σ ^ 2 = 1)
    (hτ : τ ^ 2 = 1) (θ η : ℝ) :
    source c b (wave b σ pole θ) (wave b τ lower η) = 2 * c.gY * (σ - τ) := by
  rw [source, wave_moment b hσ pole_unit, wave_moment b hτ lower_unit]
  ring

theorem wave_source_iff {c : Couplings} (hg : c.gY ≠ 0) (b : Mode)
    {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) (θ η : ℝ) :
    source c b (wave b σ pole θ) (wave b τ lower η) = 0 ↔ σ = τ := by
  rw [wave_source c b hσ hτ]
  simp [hg, sub_eq_zero]

theorem wave_deriv {θ : ℝ → ℝ} {w t : ℝ} (hd : HasDerivAt θ w t)
    (b : Mode) (σ : ℝ) (u : SeedPair) :
    HasDerivAt (fun s => wave b σ u (θ s))
      ((-Complex.I) • ((w : ℂ) • wave b σ u (θ t))) t := by
  have hr : HasDerivAt (fun s => rot (-θ s))
      ((-Complex.I) * (w : ℂ) * rot (-θ t)) t := by
    refine ((hasDerivAt_rot (-θ t)).scomp t hd.neg).congr_deriv ?_
    rw [Complex.real_smul, Complex.ofReal_neg]
    ring
  refine (hr.smul_const (basisSpin b σ u)).congr_deriv ?_
  simp only [wave, mul_smul]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem neutral_wave_law (c : Couplings) (b : Mode) (q : ℝ) {σ τ : Sites n → ℝ}
    (hσ : ∀ x, σ x ^ 2 = 1) (hτ : ∀ x, τ x ^ 2 = 1)
    (θ η φ πh : Sites n → ℝ) (A : LinkArray n) :
    Law (quartet c b q) (lock (fun x => wave b (σ x) pole (θ x))
      (fun x => wave b (τ x) lower (η x)) A 0 φ πh) := by
  rw [law_lock_iff]
  funext x
  rw [twoSpeciesGauss, wave_density b (hτ x) lower_unit, wave_density b (hσ x) pole_unit]
  simp [divergence, diff]

/-- At every site, independently of m, r, q and the abelian potential, the
two copies with opposite mass eigenvalues are allowed by both Gauss laws
yet give a nonzero radial acceleration in a unit vacuum. -/
theorem neutral_acceleration {c : Couplings} (hv : vacuum c) (hg : c.gY ≠ 0)
    (b : Mode) (q : ℝ) (A : LinkArray n) :
    ∃ P D : DiracField n,
      Law (quartet c b q) (frozen P D A 0) ∧
      ∀ x, diracInner (P x) (D x) = 0 ∧ diracDensity (P x) = 2 ∧ diracDensity (D x) = 2 ∧
        source c b (P x) (D x) = 4 * c.gY ∧ kg c b P D 1 x = -(4 * c.gY) ∧
        kg c b P D 1 x ≠ 0 := by
  let P : DiracField n := fun _ => wave b 1 pole 0
  let D : DiracField n := fun _ => wave b (-1) lower 0
  have hp : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hd : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine ⟨P, D, neutral_wave_law c b q (σ := fun _ => 1) (τ := fun _ => -1)
    (fun _ => hp) (fun _ => hd) 0 0 1 0 A, fun x => ?_⟩
  have hs : source c b (P x) (D x) = 4 * c.gY := by
    rw [show P x = wave b 1 pole 0 from rfl, show D x = wave b (-1) lower 0 from rfl,
      wave_source c b hp hd]
    ring
  have hk : kg c b P D 1 x = -(4 * c.gY) := by
    change lap (fun _ => 1) x - slope c 1 - source c b (P x) (D x) = _
    rw [lap_const, (slope_one_iff c).mpr hv, hs, sub_zero, zero_sub]
  exact ⟨wave_orthogonal b _ _ _ _, wave_density b hp pole_unit _, wave_density b hd lower_unit _,
    hs, hk, by rw [hk]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hg)⟩

end SeedCore.V5.RadialU

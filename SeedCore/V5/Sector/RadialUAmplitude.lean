import SeedCore.V5.Sector.RadialUWave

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

/-! The common amplitude sets the strength of the source independently
of the Yukawa coupling. Its sign can be selected by interchanging the
two mass eigenvalues without changing the electric charges. -/

variable {σ : ℝ}

theorem wave_amplitude (b : Mode) (σ a : ℝ) (u : SeedPair) (θ : ℝ) :
    wave b σ ((a : ℂ) • u) θ = (a : ℂ) • wave b σ u θ := by
  have he : basisSpin b σ ((a : ℂ) • u) = (a : ℂ) • basisSpin b σ u := by
    apply Prod.ext
    · rfl
    · exact smul_comm ((σ : ℂ) * chirality b) (a : ℂ) u
  rw [wave, he, wave, smul_comm]

theorem amplitude_density (b : Mode) (hσ : σ ^ 2 = 1) (a : ℝ) {u : SeedPair}
    (hu : normSq u = 1) (θ : ℝ) :
    diracDensity (wave b σ ((a : ℂ) • u) θ) = 2 * a ^ 2 := by
  rw [wave_amplitude, ← copySpin_density 0, copySpin_smul, jrDensity_scale,
    copySpin_density, wave_density b hσ hu, mul_comm]

theorem amplitude_moment (b : Mode) (hσ : σ ^ 2 = 1) (a : ℝ) {u : SeedPair}
    (hu : normSq u = 1) (θ : ℝ) :
    moment b (wave b σ ((a : ℂ) • u) θ) = σ * (2 * a ^ 2) := by
  have h (p : DiracSpinor) : diracInner p ((σ : ℂ) • p) = (σ : ℂ) * diracInner p p := by
    simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]
  rw [moment, wave_eigen b hσ, h, diracInner_self, amplitude_density b hσ a hu,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem amplitude_source (c : Couplings) (b : Mode) (hσ : σ ^ 2 = 1) (a θ η : ℝ) :
    source c b (wave b σ ((a : ℂ) • pole) θ) (wave b (-σ) ((a : ℂ) • lower) η) =
      4 * c.gY * σ * a ^ 2 := by
  have hn : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  rw [source, amplitude_moment b hσ a pole_unit, amplitude_moment b hn a lower_unit]
  ring

theorem amplitude_orthogonal (b : Mode) (σ a θ η : ℝ) :
    diracInner (wave b σ ((a : ℂ) • pole) θ) (wave b (-σ) ((a : ℂ) • lower) η) = 0 := by
  simp [wave, basisSpin, pole, lower, diracInner, pairInner]

/-- At fixed λ and any nonzero signed gY the same positive source can be
realized by finite, positive matter density on both branches. -/
theorem tune_amplitude {g k : ℝ} (hg : g ≠ 0) (hk : 0 < k) :
    ∃ σ a : ℝ, σ ^ 2 = 1 ∧ 0 < a ∧ 4 * g * σ * a ^ 2 = 9 * k ^ 2 ∧
      2 * a ^ 2 = 9 * k ^ 2 / (2 * |g|) := by
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ g * s = |g| := by
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨-1, by norm_num, by rw [abs_of_neg h, mul_neg_one]⟩
    · exact ⟨1, by norm_num, by rw [abs_of_pos h, mul_one]⟩
  have hp := abs_pos.mpr hg
  have hu : 0 < 9 * k ^ 2 / (4 * |g|) := by positivity
  refine ⟨s, Real.sqrt _, hs, Real.sqrt_pos.mpr hu, ?_, ?_⟩
  · rw [Real.sq_sqrt hu.le, mul_assoc (4 : ℝ) g, he]
    field_simp
  · rw [Real.sq_sqrt hu.le]
    ring

end SeedCore.V5.RadialU

import SeedCore.V5.Sector.RadialUModes
import SeedCore.V5.Sector.RadialU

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

/-! The exact spin and current equations for mass eigenmodes. The
condition on m is only for these explicit solutions: in chiral mode a
nonzero bare mass does not preserve an axial eigenspace. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem dw_uniform (m r q : ℝ) (p : DiracSpinor) (x : Sites n) :
    diracWilsonH m r q 0 (fun _ => p) x = (m : ℂ) • betaSpin p := by
  have hk (s : ℝ) (v : SeedPair) : weylKin s q 0 (fun _ => v) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hd : covDiff q 0 a (fun _ => v) x = 0 := by simp [covDiff, gridLink_zero]
    have hp : pauli a 0 = 0 := by simpa only [sub_self] using pauli_sub a v v
    rw [hd, hp, smul_zero]
  have hw (v : SeedPair) : wilsonLap q 0 (fun _ => v) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [gridLink_zero, star_one, one_smul, two_smul]
    abel
  apply Prod.ext <;> simp [diracWilsonH, massWilsonOp, hk, hw, betaSpin]

theorem wave_block {b : Mode} {m : ℝ} (hm : b = .scalar ∨ m = 0)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (u : SeedPair) (θ g h : ℝ) :
    (m : ℂ) • betaSpin (wave b σ u θ) +
      ((g * h : ℝ) : ℂ) • massOp b (wave b σ u θ) =
    ((σ * (m + g * h) : ℝ) : ℂ) • wave b σ u θ := by
  have he : (m : ℂ) • betaSpin (wave b σ u θ) =
      (m : ℂ) • massOp b (wave b σ u θ) := by
    rcases hm with rfl | rfl
    · rfl
    · simp
  rw [he, wave_eigen b hσ, Complex.ofReal_mul σ, Complex.ofReal_add]
  module

theorem wave_kinetic (b : Mode) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (u : SeedPair) (θ : ℝ) (a : Fin 3) :
    pairInner (wave b σ u θ).2 (pauli a (wave b σ u θ).2) =
      pairInner (wave b σ u θ).1 (pauli a (wave b σ u θ).1) := by
  rw [wave_right, pauli_smul, pairInner_smul_left, pairInner_smul_right,
    ← mul_assoc, unit_chirality b hσ, one_mul]

theorem current_same (r q : ℝ) (P : DiracField n)
    (a : Fin 3) (x : Sites n) (h : P (after a x) = P x)
    (hp : pairInner (P x).2 (pauli a (P x).2) = pairInner (P x).1 (pauli a (P x).1)) :
    diracWilsonCurrent r q 0 P a x = 0 := by
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    gridLink_zero, star_one, one_smul, h, hp, ← pairInner_conj (P x).1 (P x).2]
  simp

theorem current_uniform (b : Mode) (r q : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (u : SeedPair) (θ : ℝ) (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r q 0 (fun _ => wave b σ u θ) a x = 0 :=
  current_same r q _ a x rfl (wave_kinetic b hσ u θ a)

def uniformWave (b : Mode) (σ : ℝ) (u : SeedPair) (θ : ℝ → ℝ) :
    ℝ → DiracField n := fun t _ => wave b σ u (θ t)

theorem dw_wave {c : Couplings} {b : Mode} (hm : b = .scalar ∨ c.m = 0)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (u : SeedPair) (q g : ℝ)
    {θ h : ℝ → ℝ} (hd : ∀ t, HasDerivAt θ (σ * (c.m + g * h t)) t)
    (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => uniformWave b σ u θ s x)
      ((-Complex.I) • radialDW b c.m c.r g q 0 (fun _ => h t)
        (uniformWave b σ u θ t) x) t := by
  unfold uniformWave
  rw [radialDW, dw_uniform, wave_block hm hσ]
  exact wave_deriv (hd t) b σ u

/-- All six equations for a homogeneous ansatz reduce to the four phase
and radius relations below. There is no restriction on the Wilson parameter. -/
theorem uniform_solution {c : Couplings} {b : Mode} (hm : b = .scalar ∨ c.m = 0)
    (q : ℝ) {σ τ : ℝ} (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    {θ η h v : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt θ (σ * (c.m + c.gY * h t)) t)
    (hd : ∀ t, HasDerivAt η (τ * (c.m + (-c.gY) * h t)) t)
    (hf : ∀ t, HasDerivAt h (v t) t)
    (hk : ∀ t, HasDerivAt v (-slope c (h t) - 2 * c.gY * (σ - τ)) t) :
    RadialSystem (n := n) c b q (uniformWave b σ pole θ) (uniformWave b τ lower η)
      0 0 (fun t _ => h t) (fun t _ => v t) := by
  refine ⟨⟨dw_wave (c := c) hm hσ pole (-q) c.gY hp,
      dw_wave (c := c) hm hτ lower q (-c.gY) hd,
    ?_, ?_⟩, fun t _ => hf t, ?_⟩
  · intro t a x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    have jp : diracWilsonCurrent c.r (-q) 0 (uniformWave b σ pole θ t) a x = 0 :=
      current_uniform b c.r (-q) hσ pole (θ t) a x
    have jd : diracWilsonCurrent c.r q 0 (uniformWave b τ lower η t) a x = 0 :=
      current_uniform b c.r q hτ lower (η t) a x
    simp only [Pi.zero_apply, magnetic_zero, twoSpeciesCurrent, jd, jp, sub_zero, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)
  · intro t x
    rw [kg, lap_const, zero_sub]
    unfold uniformWave
    rw [wave_source c b hσ hτ]
    exact hk t

end SeedCore.V5.RadialU

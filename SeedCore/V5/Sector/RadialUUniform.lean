import SeedCore.V5.Sector.RadialUWave
import SeedCore.V5.Sector.RadialUFrozen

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

/-! Explicit homogeneous solutions with dynamical fermions. The initial
Higgs field and its momentum agree in the balanced and unbalanced case.
When λ = 0 the latter has a uniform constant acceleration. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def phaseP (c : Couplings) (t : ℝ) : ℝ := (c.m + c.gY) * t

def phaseD (c : Couplings) (t : ℝ) : ℝ := (c.m - c.gY) * t

/-- Two occupied orthogonal spin directions in the same mass eigenspace
give an exactly constant Higgs solution for all t. -/
theorem balanced_solution {c : Couplings} {b : Mode}
    (hm : b = .scalar ∨ c.m = 0) (hv : vacuum c) (q : ℝ) :
    let P := uniformWave (n := n) b 1 pole (phaseP c)
    let D := uniformWave (n := n) b 1 lower (phaseD c)
    LocalSystem (quartet c b q) (fun t => frozen (P t) (D t) 0 0) ∧
    (∀ t, Law (quartet c b q) (frozen (P t) (D t) 0 0)) ∧
    ∀ t x, diracInner (P t x) (D t x) = 0 ∧ diracDensity (P t x) = 2 ∧
      diracDensity (D t x) = 2 ∧ source c b (P t x) (D t x) = 0 := by
  dsimp only
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · apply (local_lock_iff (n := n) c b q (uniformWave b 1 pole (phaseP c))
      (uniformWave b 1 lower (phaseD c)) 0 0 1 0).mpr
    apply uniform_solution (n := n) (c := c) hm q h1 h1 (θ := phaseP c) (η := phaseD c)
      (h := fun _ => 1) (v := fun _ => 0)
    · intro t
      exact ((hasDerivAt_id' t).const_mul (c.m + c.gY)).congr_deriv (by ring)
    · intro t
      exact ((hasDerivAt_id' t).const_mul (c.m - c.gY)).congr_deriv (by ring)
    · exact fun t => hasDerivAt_const t _
    · intro t
      rw [(slope_one_iff c).mpr hv, sub_self, mul_zero, neg_zero, sub_zero]
      exact hasDerivAt_const _ _
  · intro t
    exact neutral_wave_law c b q (σ := fun _ => 1) (τ := fun _ => 1)
      (fun _ => h1) (fun _ => h1) (fun _ => phaseP c t) (fun _ => phaseD c t) 1 0 0
  · intro t x
    unfold uniformWave
    refine ⟨wave_orthogonal b _ _ _ _, wave_density b h1 pole_unit _,
      wave_density b h1 lower_unit _, ?_⟩
    rw [wave_source c b h1 h1, sub_self, mul_zero]

def fall (g t : ℝ) : ℝ := 1 - 2 * g * t ^ 2

def fallSpeed (g t : ℝ) : ℝ := -4 * g * t

def fallPhase (g m t : ℝ) : ℝ := m * t + g * (t - 2 * g * t ^ 3 / 3)

theorem fallPhase_deriv (g m t : ℝ) :
    HasDerivAt (fallPhase g m) (m + g * fall g t) t := by
  have h := hasDerivAt_id' t
  refine ((h.const_mul m).add ((h.sub (((h.pow 3).const_mul (2 * g)).div_const 3)).const_mul g)).congr_deriv ?_
  unfold fall
  push_cast
  ring

theorem fall_deriv (g t : ℝ) : HasDerivAt (fall g) (fallSpeed g t) t := by
  refine ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).pow 2).const_mul (2 * g))).congr_deriv ?_
  unfold fallSpeed
  push_cast
  ring

/-- Opposite mass signs, nonzero force for gY ≠ 0, and a global exact
parabolic radius. Valid on every lattice, including r ≠ 0. -/
theorem accelerated_solution {c : Couplings} {b : Mode}
    (hm : b = .scalar ∨ c.m = 0) (hl : c.lam = 0) (q : ℝ) :
    let P := uniformWave (n := n) b 1 pole (fallPhase c.gY c.m)
    let D := uniformWave (n := n) b (-1) lower (fallPhase c.gY (-c.m))
    let Z := fun t => lock (P t) (D t) 0 0 (fun _ => fall c.gY t) (fun _ => fallSpeed c.gY t)
    LocalSystem (quartet c b q) Z ∧ Z 0 = frozen (P 0) (D 0) 0 0 ∧
    (∀ t, Law (quartet c b q) (Z t)) ∧
    ∀ t x, diracInner (P t x) (D t x) = 0 ∧ diracDensity (P t x) = 2 ∧
      diracDensity (D t x) = 2 ∧ source c b (P t x) (D t x) = 4 * c.gY := by
  dsimp only
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (local_lock_iff (n := n) c b q (uniformWave b 1 pole (fallPhase c.gY c.m))
      (uniformWave b (-1) lower (fallPhase c.gY (-c.m))) 0 0 (fun t _ => fall c.gY t)
      (fun t _ => fallSpeed c.gY t)).mpr
    apply uniform_solution (n := n) (c := c) hm q h1 hn (θ := fallPhase c.gY c.m)
      (η := fallPhase c.gY (-c.m)) (h := fall c.gY) (v := fallSpeed c.gY)
    · intro t
      rw [one_mul]
      exact fallPhase_deriv _ _ _
    · intro t
      exact (fallPhase_deriv c.gY (-c.m) t).congr_deriv (by ring)
    · exact fall_deriv _
    · intro t
      refine ((hasDerivAt_id' t).const_mul (-4 * c.gY)).congr_deriv ?_
      rw [slope, hl]
      ring
  · have hf : fall c.gY 0 = 1 := by simp [fall]
    have hv : fallSpeed c.gY 0 = 0 := by simp [fallSpeed]
    rw [hf, hv]
    rfl
  · intro t
    exact neutral_wave_law c b q (σ := fun _ => 1) (τ := fun _ => -1)
      (fun _ => h1) (fun _ => hn) (fun _ => fallPhase c.gY c.m t)
      (fun _ => fallPhase c.gY (-c.m) t) (fun _ => fall c.gY t) (fun _ => fallSpeed c.gY t) 0
  · intro t x
    unfold uniformWave
    refine ⟨wave_orthogonal b _ _ _ _, wave_density b h1 pole_unit _,
      wave_density b hn lower_unit _, ?_⟩
    rw [wave_source c b h1 hn]
    ring

theorem fall_ne_one {g t : ℝ} (hg : g ≠ 0) (ht : t ≠ 0) : fall g t ≠ 1 := by
  have hn : 2 * g * t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) (pow_ne_zero _ ht)
  exact fun h => hn (by unfold fall at h; linarith)

end SeedCore.V5.RadialU

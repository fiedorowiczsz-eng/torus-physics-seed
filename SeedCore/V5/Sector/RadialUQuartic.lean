import SeedCore.V5.Sector.RadialUQuarticEq
import SeedCore.V5.Sector.RadialUAmplitude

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

/-! A spatially uniform periodic Higgs solution with nonzero Yukawa
force. The two sign choices and the two amplitudes are independent of
the electric charge. Both spinor phases integrate the actual radius. -/

namespace Quartic

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {k σ a : ℝ} {c : Couplings} {b : Mode}

def up (z : Orbit k) (c : Couplings) (b : Mode) (σ a : ℝ) : ℝ → DiracField n :=
  uniformWave b σ ((a : ℂ) • pole) (phase z σ c.m c.gY)

def down (z : Orbit k) (c : Couplings) (b : Mode) (σ a : ℝ) : ℝ → DiracField n :=
  uniformWave b (-σ) ((a : ℂ) • lower) (phase z (-σ) c.m (-c.gY))

def path (z : Orbit k) (c : Couplings) (b : Mode) (σ a t : ℝ) : World n Four :=
  lock (up z c b σ a t) (down z c b σ a t) 0 0 (fun _ => z.radius t) (fun _ => z.velocity t)

theorem Orbit.solution (z : Orbit k) (hm : b = .scalar ∨ c.m = 0)
    (hl : c.lam = 8 * k ^ 2) (hv : c.v ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (ha : 4 * c.gY * σ * a ^ 2 = 9 * k ^ 2) (q : ℝ) :
    LocalSystem (n := n) (quartet c b q) (path z c b σ a) := by
  have hn : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  apply (local_lock_iff (n := n) c b q (up z c b σ a) (down z c b σ a) 0 0
    (fun t _ => z.radius t) (fun t _ => z.velocity t)).mpr
  refine ⟨⟨dw_wave (c := c) hm hσ ((a : ℂ) • pole) (-q) c.gY
      (phase_deriv z σ c.m c.gY),
    dw_wave (c := c) hm hn ((a : ℂ) • lower) q (-c.gY)
      (phase_deriv z (-σ) c.m (-c.gY)), ?_, ?_⟩,
    fun t _ => z.radius_deriv t, ?_⟩
  · intro t j x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const _ _
  · intro t j x
    have jp : diracWilsonCurrent c.r (-q) 0 (up z c b σ a t) j x = 0 :=
      current_uniform b c.r (-q) hσ ((a : ℂ) • pole) (phase z σ c.m c.gY t) j x
    have jd : diracWilsonCurrent c.r q 0 (down z c b σ a t) j x = 0 :=
      current_uniform b c.r q hn ((a : ℂ) • lower) (phase z (-σ) c.m (-c.gY) t) j x
    simp only [Pi.zero_apply, magnetic_zero, twoSpeciesCurrent, jd, jp, sub_zero, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)
  · intro t x
    rw [kg, lap_const, zero_sub]
    unfold up down uniformWave
    rw [amplitude_source c b hσ, ha]
    exact z.velocity_deriv hl hv t

theorem Orbit.neutral (z : Orbit k) (c : Couplings) (b : Mode) (hσ : σ ^ 2 = 1)
    (a q t : ℝ) :
    Law (quartet c b q) (path (n := n) z c b σ a t) ∧
    ∀ x : Sites n, diracInner (up z c b σ a t x) (down z c b σ a t x) = 0 ∧
      diracDensity (up z c b σ a t x) = 2 * a ^ 2 ∧
      diracDensity (down z c b σ a t x) = 2 * a ^ 2 ∧
      source c b (up z c b σ a t x) (down z c b σ a t x) = 4 * c.gY * σ * a ^ 2 := by
  have hn : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  constructor
  · rw [path, law_lock_iff]
    funext x
    rw [twoSpeciesGauss]
    unfold up down uniformWave
    rw [amplitude_density b hn a lower_unit, amplitude_density b hσ a pole_unit]
    simp [divergence, diff]
  · intro x
    unfold up down uniformWave
    exact ⟨amplitude_orthogonal b _ _ _ _, amplitude_density b hσ a pole_unit _,
      amplitude_density b hn a lower_unit _, amplitude_source c b hσ a _ _⟩

end Quartic

end SeedCore.V5.RadialU

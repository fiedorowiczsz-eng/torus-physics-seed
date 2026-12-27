import SeedCore.V5.Sector.RadialUSites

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

namespace Standing

def plus (c : Couplings) (b : Mode) : ℝ → DiracField twoSites :=
  spinField b sign pole (angle c.gY c.m c.gY sign)

def minus (c : Couplings) (b : Mode) : ℝ → DiracField twoSites :=
  spinField b (-sign) lower (angle c.gY c.m (-c.gY) (-sign))

def path (c : Couplings) (b : Mode) (t : ℝ) : World twoSites Four :=
  lock (plus c b t) (minus c b t) 0 0 (radius c.gY t) (velocity c.gY t)

theorem neg_sign_sq (x : Sites twoSites) : (-sign) x ^ 2 = 1 := by
  rw [Pi.neg_apply, neg_sq, sign_sq]

theorem local_source (c : Couplings) (b : Mode) (t : ℝ) (x : Sites twoSites) :
    source c b (plus c b t x) (minus c b t x) = 4 * c.gY * sign x := by
  unfold plus minus spinField
  rw [wave_source c b (sign_sq x) (neg_sign_sq x), Pi.neg_apply]
  ring

theorem neutral (c : Couplings) (b : Mode) (q t : ℝ) :
    Law (quartet c b q) (path c b t) ∧
    ∀ x, diracInner (plus c b t x) (minus c b t x) = 0 ∧
      diracDensity (plus c b t x) = 2 ∧ diracDensity (minus c b t x) = 2 := by
  exact ⟨neutral_wave_law c b q sign_sq neg_sign_sq
    (angle c.gY c.m c.gY sign t) (angle c.gY c.m (-c.gY) (-sign) t)
    (radius c.gY t) (velocity c.gY t) 0, fun x =>
    ⟨wave_orthogonal b _ _ _ _, wave_density b (sign_sq x) pole_unit _,
      wave_density b (neg_sign_sq x) lower_unit _⟩⟩

theorem system {c : Couplings} {b : Mode} (hm : b = .scalar ∨ c.m = 0)
    (hr : c.r = 0) (hl : c.lam = 0) (q : ℝ) :
    RadialSystem c b q (plus c b) (minus c b) 0 0 (radius c.gY) (velocity c.gY) := by
  have hp : pairInner pole (pauli 0 pole) = 0 := by simp [pole, pauli, linearStep, pairInner]
  have hd : pairInner lower (pauli 0 lower) = 0 := by simp [lower, pauli, linearStep, pairInner]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, radius_deriv _, ?_⟩
  · intro t x
    rw [hr]
    exact spinField_evolves hm (-q) c.gY sign_sq pole (angle_deriv c.gY c.m c.gY sign) t x
  · intro t x
    rw [hr]
    exact spinField_evolves hm q (-c.gY) neg_sign_sq lower
      (angle_deriv c.gY c.m (-c.gY) (-sign)) t x
  · intro t a x
    simp only [Pi.zero_apply, neg_zero]
    exact hasDerivAt_const _ _
  · intro t a x
    have jp : diracWilsonCurrent 0 (-q) 0 (plus c b t) a x = 0 :=
      spinField_current b (-q) sign_sq hp (angle c.gY c.m c.gY sign) t a x
    have jd : diracWilsonCurrent 0 q 0 (minus c b t) a x = 0 :=
      spinField_current b q neg_sign_sq hd (angle c.gY c.m (-c.gY) (-sign)) t a x
    simp only [Pi.zero_apply, magnetic_zero, hr, twoSpeciesCurrent, jp, jd, sub_zero, mul_zero]
    exact hasDerivAt_const t (0 : ℝ)
  · intro t x
    rw [kg, local_source, slope, hl, mul_zero, zero_mul, zero_mul, sub_zero]
    exact velocity_deriv _ _ _

theorem local_solution {c : Couplings} {b : Mode} (hm : b = .scalar ∨ c.m = 0)
    (hr : c.r = 0) (hl : c.lam = 0) (q : ℝ) :
    LocalSystem (quartet c b q) (path c b) :=
  (local_lock_iff c b q (plus c b) (minus c b) 0 0 (radius c.gY) (velocity c.gY)).mpr
    (system hm hr hl q)

theorem initial (c : Couplings) (b : Mode) :
    path c b 0 = frozen (plus c b 0) (minus c b 0) 0 0 := by
  have hφ : radius c.gY 0 = 1 := by funext x; simp [radius]
  have hπ : velocity c.gY 0 = 0 := by funext x; simp [velocity]
  rw [path, hφ, hπ, frozen]

/-- The Higgs position and momentum repeat after π. This makes no
periodicity claim about the full spinors, which carry their own phases. -/
theorem periodic (g t : ℝ) :
    radius g (t + Real.pi) = radius g t ∧ velocity g (t + Real.pi) = velocity g t := by
  have he : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  constructor <;> funext x
  · rw [radius, he, Real.cos_add_two_pi, radius]
  · rw [velocity, he, Real.sin_add_two_pi, velocity]

theorem nonconstant {g : ℝ} (hg : g ≠ 0) (x : Sites twoSites) :
    radius g (Real.pi / 2) x ≠ radius g 0 x := by
  have hn : sign x ≠ 0 := by unfold sign; split <;> norm_num
  have hs : g * sign x ≠ 0 := mul_ne_zero hg hn
  simp only [radius, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi,
    mul_zero, Real.cos_zero]
  intro he
  exact hs (by linarith)

end Standing

end SeedCore.V5.RadialU

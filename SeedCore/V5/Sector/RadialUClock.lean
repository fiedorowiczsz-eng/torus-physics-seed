import SeedCore.V5.Sector.RadialUWave
import SeedCore.V5.YangMills.B1YMPicard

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

/-! A clock for a spatially uniform nonlinear oscillation. The first
coordinate parametrizes the orbit by an angle, the second integrates
the signed radius for the fermion phases. Its speed stays bounded and
strictly positive in the angular coordinate. -/

namespace Quartic

def value (x : ℝ) : ℝ := (3 + Real.cos x) / 4

def radicand (x : ℝ) : ℝ := (Real.cos x + 6) ^ 2 - 13

def angular (k x : ℝ) : ℝ := k * Real.sqrt (radicand x)

def tangentValue (k x : ℝ) : ℝ := -Real.sin x * angular k x / 4

theorem value_range (x : ℝ) : 1 / 2 ≤ value x ∧ value x ≤ 1 := by
  unfold value
  constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x]

theorem radicand_range (x : ℝ) : 12 ≤ radicand x ∧ radicand x ≤ 36 := by
  have hl := Real.neg_one_le_cos x
  have hu := Real.cos_le_one x
  unfold radicand
  constructor <;> nlinarith

theorem radicand_pos (x : ℝ) : 0 < radicand x :=
  lt_of_lt_of_le (by norm_num) (radicand_range x).1

theorem angular_range {k : ℝ} (hk : 0 < k) (x : ℝ) :
    3 * k ≤ angular k x ∧ angular k x ≤ 6 * k := by
  have hs := Real.sq_sqrt (radicand_pos x).le
  have ht := Real.sqrt_nonneg (radicand x)
  obtain ⟨hl,hu⟩ := radicand_range x
  rw [angular, mul_comm k]
  exact ⟨mul_le_mul_of_nonneg_right (by nlinarith) hk.le,
    mul_le_mul_of_nonneg_right (by nlinarith) hk.le⟩

theorem angular_smooth (k : ℝ) : ContDiff ℝ 1 (angular k) := by
  have hr : ContDiff ℝ 1 radicand := by unfold radicand; fun_prop
  exact contDiff_const.mul (hr.sqrt (fun x => (radicand_pos x).ne'))

def generator (k : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (angular k z.1, value z.1)

theorem generator_smooth (k : ℝ) : ContDiff ℝ 1 (generator k) := by
  have hv : ContDiff ℝ 1 value := by unfold value; fun_prop
  exact ((angular_smooth k).comp contDiff_fst).prodMk (hv.comp contDiff_fst)

theorem generator_bound {k : ℝ} (hk : 0 < k) (z : ℝ × ℝ) :
    ‖generator k z‖ ≤ 1 + 6 * k := by
  obtain ⟨ha,hb⟩ := angular_range hk z.1
  obtain ⟨hc,hd⟩ := value_range z.1
  rw [generator, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

structure Orbit (k : ℝ) where
  angle : ℝ → ℝ
  integral : ℝ → ℝ
  start : angle 0 = 0
  base : integral 0 = 0
  turn : ∀ t, HasDerivAt angle (angular k (angle t)) t
  primitive : ∀ t, HasDerivAt integral (value (angle t)) t

/-- Only the auxiliary bounded two-coordinate ODE is solved here. -/
theorem orbit_exists {k : ℝ} (hk : 0 < k) : Nonempty (Orbit k) := by
  have hb (T : ℝ) (_ : 0 < T) :
      ∃ R : ℝ, ∀ (s : ℝ → ℝ × ℝ) (η : ℝ → ℝ), s 0 = 0 → (∀ t, |η t| ≤ 1) →
        (∀ t ∈ Set.Icc (-T) T, HasDerivAt s (η t • generator k (s t)) t) →
        ∀ t ∈ Set.Icc (-T) T, ‖s t‖ ≤ R := by
    obtain ⟨R,hR⟩ := gronwall_window 0 0 (1 + 6 * k) T
    refine ⟨R, fun s η hs hη hd t ht => ?_⟩
    have hg (u : ℝ) (_ : u ∈ Set.Icc (-T) T) :
        ‖η u • generator k (s u)‖ ≤ 0 * ‖s u‖ + (1 + 6 * k) := by
      rw [norm_smul, Real.norm_eq_abs, zero_mul, zero_add]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hη u)).trans (generator_bound hk _)
    have h := symmetric_growth (f := s) (d := fun u => η u • generator k (s u))
      (A := 0) (B := 1 + 6 * k) hd hg t ht
    rw [hs, norm_zero] at h
    exact h.trans (hR t ht)
  obtain ⟨s,⟨hs,hd⟩,_⟩ := global_by_bound (generator_smooth k) 0 hb
  exact ⟨⟨fun t => (s t).1, fun t => (s t).2, congrArg Prod.fst hs, congrArg Prod.snd hs,
    fun t => ((derivative_prod_iff _ _ _).mp (hd t)).1,
    fun t => ((derivative_prod_iff _ _ _).mp (hd t)).2⟩⟩

end Quartic

end SeedCore.V5.RadialU

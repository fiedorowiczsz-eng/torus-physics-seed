import SeedCore.V5.Witness.UniWitnessSweep
import Mathlib.Analysis.Real.Pi.Bounds
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Synthesis

open SeedCore.V5.Product SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced halfBranch capEnergy capMagnetic)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding join pi
open Topology
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {u : SeedPair} (hu : normSq u = 1)
  {c : Couplings} {b : Mode} {q v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

/-- An integer-valued input. In the first two windows the absolute flux
is above 17, even though A and the flux vanish initially. -/
theorem preset_bounds :
    sufficient 0 (pi/4) 0 1 ≤ 80 ∧ 17 < LightU.largeFlux (pi/4) 0 := by
  have hp := Real.pi_pos
  have he : LightU.largeFlux (pi/4) 0 = 9*pi/4 + 9 + 4/pi := by
    dsimp [LightU.largeFlux]
    rw [max_eq_right (by positivity),abs_of_pos (by positivity : 0 < pi/4)]
    field_simp
    ring
  have hd : 4/pi ≤ 4/3 := by
    rw [div_le_iff₀ hp]
    linarith [Real.pi_gt_three]
  have hl : 1 < 4/pi := by
    rw [lt_div_iff₀ hp]
    linarith [Real.pi_lt_four]
  constructor
  · rw [sufficient,he,Slab.ceilingJ,abs_zero,abs_of_pos (by positivity : 0 < pi/4),horizon]
    norm_num
    nlinarith [Real.pi_lt_d2]
  · rw [he]
    linarith [Real.pi_gt_d2]

def TwoWindows (w : ℝ → World n Four) : Prop :=
  (∀ t ∈ Set.Icc (pi/12) (5*pi/12), 17 < field (w t)) ∧
  (∀ t ∈ Set.Icc (7*pi/12) (11*pi/12), field (w t) < -17) ∧
  ∀ T : ℝ, |T| ≤ 17 → ∃ t ∈ Set.Icc (5*pi/12) (7*pi/12), field (w t) = T

theorem concrete_run (h : Even (n 0)) (c : Couplings) (b : Mode)
    (hr : c.r = 0) (hy : c.gY = 0) (hv : vacuum c) :
    ∃! w, Programmed hu h c b (pi/4) 0 1 80 w ∧ TwoWindows w := by
  obtain ⟨hl,ht⟩ := preset_bounds
  obtain ⟨w,hw,he⟩ := explicit_launch hu h c b hy hv (by positivity : pi/4 ≠ 0)
    0 1 80 (hr.symm ▸ hl)
  refine ⟨w,⟨hw,?_,?_,?_⟩,fun y hY => he y hY.1⟩
  · intro t h₁
    have hx : t ∈ window 0 := by simpa [window] using h₁
    simpa using ht.trans_le (hw.runs 0 (by decide) t hx).1
  · intro t h₁
    have hx : t ∈ window 1 := by
      simp only [window, Set.mem_Icc, Nat.cast_one, one_mul]
      constructor <;> linarith [h₁.1,h₁.2]
    have hz := ht.trans_le (hw.runs 1 le_rfl t hx).1
    norm_num at hz
    linarith
  · intro T hT
    have hs := hw.sweep 0 (by decide) T (hT.trans ht.le)
    simpa only [Nat.cast_zero,zero_mul,zero_div,add_zero,zero_add,one_mul,
      show pi/12+pi/2 = 7*pi/12 by ring] using hs

end SeedCore.V5.Synthesis

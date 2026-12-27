import SeedCore.V5.Green.B8Transport

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

/-!
Mode stability of the spin update, independent of frequency,
grid size, mass, Wilson coefficient, step and elapsed time.
-/

theorem polarization (x y : DiracSpinor) (s : ℝ) :
    diracInner (x + s • y) (x + s • y) =
      diracInner x x + s * (diracInner x y + diracInner y x) +
        (s:ℂ)^2 * diracInner y y := by
  simp only [diracInner,pairInner,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Complex.real_smul,star_add,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem midpoint_norm (G : DiracSpinor →L[ℂ] DiracSpinor)
    (hG : ∀ z, diracInner z (G z) = -diracInner (G z) z)
    (t : ℝ) (x y : DiracSpinor) (hh : y - (t/2) • G y = x + (t/2) • G x) :
    diracDensity y = diracDensity x := by
  let z := (1/2:ℝ) • (x+y)
  have he : y - x = t • G z := by
    have hr (v : DiracSpinor) (s : ℝ) : G (s • v) = s • G v :=
      (G.restrictScalars ℝ).map_smul s v
    unfold z
    rw [hr,map_add,smul_smul,show t * (1/2) = t/2 by ring,smul_add]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hh).trans (by abel))
  have hx : z + (-(t/2)) • G z = x := by
    rw [neg_smul,div_eq_inv_mul, mul_smul,← he]
    dsimp only [z]
    module
  have hy : z + (t/2) • G z = y := by
    rw [div_eq_inv_mul,mul_smul,← he]
    dsimp only [z]
    module
  have hz : diracInner z (G z) = -diracInner (G z) z :=
    hG z
  apply Complex.ofReal_injective
  rw [← diracInner_self,← diracInner_self,← hx,← hy,polarization,polarization,hz]
  simp

theorem spin_identity (m r : ℝ) (N : ℕ) (k : K) (t : ℝ) (x : DiracSpinor) :
    diracDensity (dStep m r N k t x) = diracDensity x :=
  midpoint_norm (dMode m r N k) (fun z => d_gen_skew _ _ z z)
    t x _ (d_midpoint m r N k t x)

theorem spin_power (m r : ℝ) (N : ℕ) (k : K) (t : ℝ) (n : ℕ) (x : DiracSpinor) :
    diracDensity ((dStep m r N k t)^[n] x) = diracDensity x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',spin_identity,ih]

theorem spin_bound {x y : DiracSpinor} (h : diracDensity y = diracDensity x) :
    ‖y‖ ≤ 2 * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [(spin_norm_compare y).1,(spin_norm_compare x).2,h]

end SeedCore.V5.B8Energy

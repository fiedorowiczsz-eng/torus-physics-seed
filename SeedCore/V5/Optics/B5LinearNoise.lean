import SeedCore.V5.Optics.B5CFLBoundary
import SeedCore.V5.Optics.B5ShapiroBridge

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Sensitivity
open B5CFL B5Shapiro
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed (waveOmega0 waveK0)
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_SharpCFLAndFermatRay
open SeedCore.L5_DiscreteOpticalInvariants
open Filter Topology Real

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {dt : ℝ}

/- Closed solutions on a finite grid are evaluated in the counting ℓ² norm. -/
variable (M : Medium n)

omit [∀ a, NeZero (n a)] in
theorem difference (x y : State n) : |stateL2 (x+y) - stateL2 y| ≤ stateL2 x := by
  simp only [stateL2,map_add]
  simpa using abs_norm_sub_norm_le (collectState n x + collectState n y) (collectState n y)

theorem evolve_add (dt : ℝ) (s u : State n) (ε : ℝ) (k : ℕ) :
    let T := opticalYeeStep dt M.ne M.np
    T^[k] (s + ε • u) = T^[k] s + ε • T^[k] u := by
  intro T
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact (map_add (M.yee dt) _ _).trans (congrArg (M.yee dt (T^[k] s) + ·)
      (map_smul (M.yee dt) ε (T^[k] u)))

theorem linear_escape {μ C : ℝ} {P : LinkArray n} (hp : M.K P = μ • P)
    (hc : dt^2*μ = 4) {s : State n} (ε : ℝ)
    (h : ∀ k : ℕ, stateL2 ((opticalYeeStep dt M.ne M.np)^[k] s) ≤ C) :
    Tendsto (fun k : ℕ =>
      stateL2 ((opticalYeeStep dt M.ne M.np)^[k] (s + ε • (P,0))) / (k:ℝ))
      atTop (𝓝 (|ε| * (|dt * μ| * linkL2 P))) := by
  let T := opticalYeeStep dt M.ne M.np
  have hh : Tendsto (fun k : ℕ => stateL2 (ε • T^[k] (P,0)) / (k:ℝ))
      atTop (𝓝 (|ε| * (|dt * μ| * linkL2 P))) := by
    simpa only [stateL2_smul,mul_div_assoc,T] using
      (M.critical_slope hp hc).const_mul |ε|
  have ht : Tendsto (fun k : ℕ => C / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun k : ℕ => stateL2 (T^[k] (s + ε • (P,0))) / (k:ℝ)
      - stateL2 (ε • T^[k] (P,0)) / (k:ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) ht
    dsimp only [T, Function.comp_apply]
    rw [← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ) from Nat.cast_nonneg k),evolve_add M]
    exact div_le_div_of_nonneg_right ((difference _ _).trans (h k)) (Nat.cast_nonneg _)
  simpa only [sub_add_cancel,zero_add,T] using hd.add hh

end SeedCore.V5.B5Sensitivity

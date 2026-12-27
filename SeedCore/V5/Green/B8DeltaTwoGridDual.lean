import SeedCore.V5.Green.B8DeltaTwoGridLp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
Second-order convergence in the real volume L² space, equivalently in
the operator norm of the integral pairing on the entire L² unit ball.
No derivatives or pointwise data of the test are needed for this bound.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Real InnerProductSpace
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ}

abbrev periodL2 (L : ℝ) := Lp ℝ 2 (volume.restrict (periodCell L))

theorem memLp_twoGridKernel_two (hL : 0 < L) (k : ℕ) :
    MemLp (twoGridKernel L k) 2 (volume.restrict (periodCell L)) :=
  (memLp_twoGridKernel_iff hL k two_ne_zero ENNReal.ofNat_ne_top).mpr (by norm_num)

theorem memLp_torusGreen_two (hL : 0 < L) :
    MemLp (torusGreen L) 2 (volume.restrict (periodCell L)) :=
  memLp_torusGreen hL two_ne_zero ENNReal.ofNat_ne_top (by norm_num)

theorem twoGridKernel_L2_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      dist ((memLp_twoGridKernel_two hL k).toLp (twoGridKernel L k))
        ((memLp_torusGreen_two hL).toLp (torusGreen L)) ≤ B * periodMesh L k ^ 2 / √(L ^ 3) := by
  obtain ⟨B, hb, hB⟩ := twoGridKernel_dist_rate
  refine ⟨B, hb, ?_⟩
  intro L hL k
  refine (hB L hL k 2 two_ne_zero ENNReal.ofNat_ne_top (by norm_num)).trans_eq ?_
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← one_div, ← Real.sqrt_eq_rpow,
    div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity),
    mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

theorem twoGridKernel_tendsto_L2 (hL : 0 < L) :
    Tendsto (fun k ↦ (memLp_twoGridKernel_two hL k).toLp (twoGridKernel L k)) atTop
      (𝓝 ((memLp_torusGreen_two hL).toLp (torusGreen L))) := by
  obtain ⟨B, _, hB⟩ := twoGridKernel_L2_rate
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (((periodMesh_tendsto L).pow 2).const_mul B).div_const √(L ^ 3)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at ht
  exact squeeze_zero (fun _ ↦ dist_nonneg) (hB L hL) ht

def periodPair {g : R3 → ℝ} (hg : MemLp g 2 (volume.restrict (periodCell L))) :
    StrongDual ℝ (periodL2 L) :=
  toDualMap ℝ (periodL2 L) (hg.toLp g)

theorem periodPair_integral {g f : R3 → ℝ}
    (hg : MemLp g 2 (volume.restrict (periodCell L)))
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    IntegrableOn (fun x ↦ g x * f x) (periodCell L) volume ∧
      periodPair hg (hf.toLp f) = ∫ x in periodCell L, g x * f x := by
  refine ⟨hg.integrable_mul hf, ?_⟩
  rw [periodPair, toDualMap_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x h₁ h₂
  rw [Real.inner_apply, h₁, h₂]

theorem twoGridKernel_dual_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, ∀ hL : 0 < L, ∀ k : ℕ,
      ‖periodPair (memLp_twoGridKernel_two hL k) - periodPair (memLp_torusGreen_two hL)‖ ≤
        B * periodMesh L k ^ 2 / √(L ^ 3) := by
  obtain ⟨B, hb, hB⟩ := twoGridKernel_L2_rate
  refine ⟨B, hb, ?_⟩
  intro L hL k
  rw [← dist_eq_norm, periodPair, periodPair, (toDualMap ℝ (periodL2 L)).isometry.dist_eq]
  exact hB L hL k

theorem twoGridKernel_pair_rate :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L → ∀ k : ℕ, ∀ f : R3 → ℝ,
      ∀ hf : MemLp f 2 (volume.restrict (periodCell L)),
        |(∫ x in periodCell L, twoGridKernel L k x * f x) -
          (∫ x in periodCell L, torusGreen L x * f x)| ≤
            B * periodMesh L k ^ 2 / √(L ^ 3) * ‖hf.toLp f‖ := by
  obtain ⟨B, hb, hB⟩ := twoGridKernel_dual_rate
  refine ⟨B, hb, ?_⟩
  intro L hL k f hf
  let T := periodPair (memLp_twoGridKernel_two hL k) - periodPair (memLp_torusGreen_two hL)
  rw [← (periodPair_integral (memLp_twoGridKernel_two hL k) hf).2,
    ← (periodPair_integral (memLp_torusGreen_two hL) hf).2, ← Real.norm_eq_abs]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB L hL k) (norm_nonneg _))

end SeedCore.V5.B8Delta

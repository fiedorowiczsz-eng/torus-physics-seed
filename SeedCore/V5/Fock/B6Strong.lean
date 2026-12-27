import SeedCore.V5.Fock.B6Action
import SeedCore.V5.Fock.B6Weights
import SeedCore.V5.Hydrogen.B6HilbertBasis

/-!
Sharp continuity distinction on the infinite sum. Rotations tending to
the identity move the k-th highest weight state by distance two. Every
fixed state still converges in Hilbert norm.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir
open Matrix
open SeedCore.V5.B6Cover SeedCore.V5.B6Hilbert
open scoped Topology InnerProductSpace

namespace SeedCore.V5.B6Action

open B6Weights Filter

def bounded (R : SO4) : Hilbert →L[ℂ] Hilbert := action R

theorem bounded_apply (R : SO4) (x : Hilbert) : bounded R x = action R x := rfl

theorem entry (R : SO4) (k : ℕ) (i j : PairIndex k) :
    ⟪shellVector ⟨k,i⟩, bounded R (shellVector ⟨k,j⟩)⟫_ℂ = (blockSO k R).val i j := by
  rw [shellVector_inner,bounded_apply,on_shell]
  change ((blockSO k R).val *ᵥ
    ((lp.single (E := Block) 2 k (EuclideanSpace.single j 1)) k).ofLp) i = _
  rw [lp.single_apply_self]
  change ((blockSO k R).val *ᵥ Pi.single j 1) i = _
  rw [mulVec_single_one]
  rfl

theorem matrix_element (t : ℝ) (k : ℕ) :
    ⟪shellUnit k, bounded (rotation t) (shellUnit k)⟫_ℂ = SeedCore.L0_Seed.rot (k*t) := by
  rw [shellUnit,entry,rotation,block_cover]
  exact first_pair k t

theorem two_distance (k : ℕ) (hk : k ≠ 0) :
    ‖bounded (rotation (Real.pi/k)) - bounded 1‖ = 2 := by
  let R := rotation (Real.pi/k)
  let T := bounded R - bounded 1
  let u := shellUnit k
  have hn : ‖u‖ = 1 := shellUnit_orthonormal.norm_eq_one _
  have hx : ⟪u,T u⟫_ℂ = -2 := by
    have ha : ⟪u,bounded R u⟫_ℂ = -1 := by
      unfold R u
      rw [shellUnit,entry,rotation,block_cover]
      exact first_sign k hk
    have hb : ⟪u,bounded 1 u⟫_ℂ = 1 := by
      rw [bounded_apply,map_one]
      change ⟪u,u⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K,hn]
      norm_num
    rw [show T u = bounded R u - bounded 1 u from rfl,inner_sub_right,ha,hb]
    norm_num
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [sub_apply,bounded_apply,bounded_apply,two_mul]
    exact (norm_sub_le _ _).trans (by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map])
  · have hb := (norm_inner_le_norm (𝕜 := ℂ) u (T u)).trans
      (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u))
    rw [hx,hn,one_mul,mul_one] at hb
    norm_num at hb
    exact hb

theorem discontinuous : ¬ ContinuousAt bounded 1 := by
  intro hc
  have hh := Metric.tendsto_nhds.mp (hc.tendsto.comp rotation_small) 1 zero_lt_one
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and hh).exists
  rw [Function.comp_apply,dist_eq_norm,two_distance k hk.ne'] at h
  norm_num at h

theorem sharp_continuity :
    (∀ x, Tendsto (fun k : ℕ => bounded (rotation (Real.pi/k)) x) atTop (𝓝 x)) ∧
    (∀ k : ℕ, k ≠ 0 → ‖bounded (rotation (Real.pi/k)) - bounded 1‖ = 2) := by
  refine ⟨fun x => ?_,two_distance⟩
  have h := (strongly_continuous x).continuousAt.tendsto.comp rotation_small
  rw [map_one] at h
  exact h

end SeedCore.V5.B6Action

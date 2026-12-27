import SeedCore.V5.Fock.B6Orbits
import SeedCore.V5.Hydrogen.B6HilbertCompact

/-! Compact operators turn the strong action into a norm-continuous orbit. -/
set_option autoImplicit false
noncomputable section

open SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir
open Matrix
open SeedCore.V5.B6Cover SeedCore.V5.B6Hilbert
open scoped Topology InnerProductSpace

namespace SeedCore.V5.B6Action


open B6Weights Filter

abbrev Op := Hilbert →L[ℂ] Hilbert
def orbit (T : Op) (R : SO4) : Op := (bounded R).comp T

theorem orbit_apply (T : Op) (R : SO4) (x : Hilbert) :
    orbit T R x = action R (T x) := rfl

theorem strong_compact {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {G : Type} [TopologicalSpace G] (A : G → X →L[ℂ] X)
    (hj : Continuous (fun p : G × X => A p.1 p.2)) {T : X →L[ℂ] X} (h : IsCompactOperator T) :
    Continuous (fun S => (A S).comp T) := by
  have hc : IsCompactOperator T.toLinearMap := h
  obtain ⟨K,hK,hs⟩ := hc.image_closedBall_subset_compact 1
  apply continuous_iff_continuousAt.mpr
  intro R
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let V := {p : G × X | ‖A p.1 p.2 - A R p.2‖ < ε/2}
  have ho : IsOpen V := isOpen_lt (hj.sub ((A R).continuous.comp continuous_snd)).norm
    continuous_const
  have ht : ({R} : Set G) ×ˢ K ⊆ V := by
    rintro ⟨S,u⟩ ⟨hs',_⟩
    change S = R at hs'
    change ‖A S u - A R u‖ < ε/2
    rw [hs',sub_self,norm_zero]
    exact half_pos hε
  obtain ⟨U,W,hU,_,hr,hk,hw⟩ := generalized_tube_lemma isCompact_singleton hK ho ht
  filter_upwards [hU.mem_nhds (hr (Set.mem_singleton R))] with S hS
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro x hx
  have hh : T x ∈ W := hk (hs ⟨x,by rw [Metric.mem_closedBall,dist_zero_right,hx],rfl⟩)
  have he : ‖A S (T x) - A R (T x)‖ < ε/2 :=
    hw (show (S,T x) ∈ U ×ˢ W from ⟨hS,hh⟩)
  rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact he.le

theorem compact_continuous {T : Op} (h : IsCompactOperator T) :
    Continuous (orbit T) :=
  strong_compact bounded joint h

theorem energy_continuous (e : ℝ) :
    Continuous (fun R => (bounded R).comp (pauliH_hilbert e)) ∧
    Continuous (fun R => (pauliH_hilbert e).comp (bounded R)) := by
  have hc := compact_continuous (pauliH_hilbert_compact e)
  refine ⟨hc,?_⟩
  have he : (fun R : SO4 => (pauliH_hilbert e).comp (bounded R)) = orbit (pauliH_hilbert e) :=
    funext fun R => commute e R
  rwa [he]

variable {T : Op} {d : ℕ → ℂ}
def Diagonal (T : Op) (d : ℕ → ℂ) : Prop := ∀ x k, T x k = d k • x k

theorem Diagonal.on_weight (h : Diagonal T d) (k : ℕ) :
    T (shellUnit k) = d k • shellUnit k := by
  refine lp.ext (funext fun j => ?_)
  rw [h,lp.coeFn_smul,Pi.smul_apply]
  by_cases hj : j = k
  · rw [hj]
  simp only [shellUnit,shellVector,lp.single_apply_ne _ _ _ hj,smul_zero]

theorem Diagonal.test (h : Diagonal T d) (k : ℕ) (hk : k ≠ 0) :
    2 * ‖d k‖ ≤ ‖orbit T (rotation (Real.pi/k)) - orbit T 1‖ := by
  let S := rotation (Real.pi/k)
  let u := shellUnit k
  let V := orbit T S - orbit T 1
  have hn : ‖u‖ = 1 := shellUnit_orthonormal.norm_eq_one _
  have ha : ⟪u, action S u⟫_ℂ = -1 := by
    unfold S u
    rw [← bounded_apply,shellUnit,entry,rotation,block_cover]
    exact first_sign k hk
  have hb : ⟪u, action 1 u⟫_ℂ = 1 := by
    rw [map_one]
    change ⟪u,u⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K,hn]
    norm_num
  have he : ⟪u,V u⟫_ℂ = -2 * d k := by
    have hu : T u = d k • u := h.on_weight k
    rw [show V u = orbit T S u - orbit T 1 u from rfl,orbit_apply,orbit_apply,hu,
      map_smul,map_smul,inner_sub_right,inner_smul_right,inner_smul_right,ha,hb]
    ring
  have hh := (norm_inner_le_norm (𝕜 := ℂ) u (V u)).trans
    (mul_le_mul_of_nonneg_left (V.le_opNorm u) (norm_nonneg u))
  rw [he,hn,one_mul,mul_one,norm_mul,norm_neg] at hh
  norm_num at hh
  exact hh

theorem Diagonal.vanish (h : Diagonal T d) (hc : ContinuousAt (orbit T) 1) :
    Tendsto d atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp
    (hc.tendsto.comp rotation_small) ε hε] with k hk he
  rw [dist_zero_right]
  rw [Function.comp_apply,dist_eq_norm] at he
  linarith [h.test k hk.ne',norm_nonneg (d k)]

end SeedCore.V5.B6Action

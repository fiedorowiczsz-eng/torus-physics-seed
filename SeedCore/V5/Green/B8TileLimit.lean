import SeedCore.V5.Green.B8OriginCell

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open Metric
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open scoped ENNReal
open B8Green (centre)
variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

theorem tile_average (hh : Tendsto h atTop (𝓝[>] 0)) (hf : ContinuousAt f 0)
    (hi : Integrable f) :
    Tendsto (fun j => (∫ x in tile (h j), f x) / h j ^ 3) atTop (𝓝 (f 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hf (ε/2) (half_pos hε)
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    (hh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hd))] with j hj hq
  have hp : 0 < h j := hj
  have ht : volume (tile (h j)) < ∞ := by rw [tile_measure]; finiteness
  have he : volume.real (tile (h j)) = h j^3 := by
    rw [measureReal_def,tile_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp.le]
  have hb : ‖∫ x in tile (h j), f x - f 0‖ ≤ (ε/2) * volume.real (tile (h j)) := by
    apply norm_setIntegral_le_of_norm_le_const ht
    intro x hx
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hδ
    rw [dist_zero_right]
    exact (tile_norm hp hx).trans_lt (by linarith)
  rw [integral_sub hi.integrableOn (integrableOn_const ht.ne),setIntegral_const,
    smul_eq_mul,he,Real.norm_eq_abs] at hb
  rw [Real.dist_eq,div_sub' (pow_ne_zero 3 hp.ne'),abs_div,abs_of_pos (pow_pos hp _),
    div_lt_iff₀ (pow_pos hp _)]
  exact hb.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity))

theorem average_limit (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun j => density (N j) (h j) f 0) atTop (𝓝 (f 0)) := by
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_ball (0:X)
  have hz (x : X) (hx : R < ‖x‖) : f x = 0 := by
    by_contra hn
    exact hx.not_ge (mem_ball_zero_iff.mp (hR (subset_closure
      (show x ∈ Function.support f from hn)))).le
  apply (tile_average H.mesh hf.continuousAt (hf.integrable_of_hasCompactSupport hs)).congr'
  filter_upwards [H.mesh.eventually self_mem_nhdsWithin,
    (H.mesh.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one),
    H.sides.eventually (eventually_ge_atTop (2*(R+1)))] with j hj hu hv
  exact (density_origin (mem_Ioi.mp hj) hu.le hz hv).symm

theorem mean_value (N : ℕ) {h : ℝ} (hh : 0 < h) (hf : Integrable f) :
    (∑ z, density N h f z) / (Fintype.card (Sites (cube (N+1))) : ℝ) =
    (∫ x, f x) / (((N+1:ℕ):ℝ)*h)^3 := by
  have hc : Fintype.card (Sites (cube (N+1))) = (N+1)^3 := by
    simp [Sites,cube,Fintype.card_pi]
  rw [hc,Nat.cast_pow,← mass hf N hh,mul_pow]
  field_simp

theorem source_limit (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun j => centre (n := cube (N j+1)) (density (N j) (h j) f) 0)
      atTop (𝓝 (f 0)) := by
  have hm : Tendsto (fun j => (∫ x, f x) / (((N j+1:ℕ):ℝ)*h j)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp H.sides)
  have ht := (average_limit H hf hs).sub hm
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [H.mesh.eventually self_mem_nhdsWithin] with j hj
  rw [centre,mean_value _ (mem_Ioi.mp hj) (hf.integrable_of_hasCompactSupport hs)]


end SeedCore.V5.B8PhysicalGreen

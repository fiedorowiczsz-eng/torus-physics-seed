import SeedCore.V5.Green.B8SingleGrid

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open Metric
variable {N : ℕ} {h R : ℝ} {x : X} {f : X → ℝ}

def tile (h : ℝ) : Set X :=
  WithLp.ofLp ⁻¹' (Set.pi univ fun _ : Fin 3 => Ioc (-h) 0)

theorem tile_measure (h : ℝ) : volume (tile h) = ENNReal.ofReal h ^ 3 := by
  have hm : MeasurableSet (Set.pi univ fun _ : Fin 3 => Ioc (-h) 0) :=
    MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc
  rw [tile, ← Measure.map_apply (PiLp.volume_preserving_ofLp _).measurable hm,
    (PiLp.volume_preserving_ofLp _).map_eq]
  simp [volume_pi_pi, Real.volume_Ioc]

theorem tile_norm (hh : 0 < h) (hx : x ∈ tile h) : ‖x‖ ≤ 2*h := by
  have hi (i : Fin 3) : (x i)^2 ≤ h^2 := by
    have hc : -h < x i ∧ x i ≤ 0 := hx i (mem_univ i)
    exact sq_le_sq' hc.1.le (hc.2.trans hh.le)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg h]

theorem bin_eq_zero (hh : 0 < h) (hl : h ≤ 1) (hx : ‖x‖ ≤ R)
    (hv : 2*(R+1) ≤ (((N+1:ℕ):ℝ)*h)) :
    bin N h x = 0 ↔ x ∈ tile h := by
  have hb := in_box hh hl (x := -x) (by rwa [norm_neg]) hv
  change siteAt h (fun i => -(x i)) ∈ box (N+1) at hb
  rw [bin,neg_eq_zero,wrap_box_zero_iff hb]
  simp only [tile,mem_preimage,Set.mem_pi,mem_univ,forall_const,mem_Ioc,
    funext_iff,siteAt,Pi.zero_apply,Int.floor_eq_iff,Int.cast_zero,zero_add]
  refine forall_congr' fun i => ?_
  change (0 ≤ -(x i) / h ∧ -(x i) / h < 1) ↔ -h < x i ∧ x i ≤ 0
  rw [le_div_iff₀ hh, div_lt_iff₀ hh]
  constructor <;> intro ha <;> constructor <;> linarith

theorem density_origin (hh : 0 < h) (hl : h ≤ 1) (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hv : 2*(R+1) ≤ (((N+1:ℕ):ℝ)*h)) :
    density N h f 0 = (∫ x in tile h, f x) / h^3 := by
  have hm : MeasurableSet (tile h) :=
    (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc).preimage
      (PiLp.volume_preserving_ofLp _).measurable
  rw [density, ← integral_indicator hm]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : ‖x‖ ≤ R
  · have hhx : 0 = bin N h x ↔ x ∈ tile h := eq_comm.trans (bin_eq_zero hh hl hx hv)
    unfold part Set.indicator
    split <;> split <;> first | rfl | solve_by_elim [hhx.mp,hhx.mpr,False.elim]
  · simp [part,Set.indicator,hs x (not_le.mp hx)]

end SeedCore.V5.B8PhysicalGreen

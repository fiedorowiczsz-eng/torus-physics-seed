import SeedCore.V5.Green.B8DeltaElectricShift
import SeedCore.V5.Green.B8DeltaElectricLimit

/-!
The leading bias at a vertex is the sum of a half-edge shift and a
finite-volume contribution. Keeping both terms permits a simultaneous
limit with arbitrary finite limit of the ratio between the two scales.
-/

set_option autoImplicit false

noncomputable section

open Filter Real Asymptotics
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {x : R3} {b : ℝ}

theorem electricLink_midpoint_bias (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hb : Tendsto (fun j ↦ (h j * (width (k j) * h j) ^ 3)⁻¹) l (𝓝 b))
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) (a : Fin 3) :
    Tendsto (fun j ↦ (electricLink (h j) (p j) (q j) a -
      coulombField (edgeMid (h j) (p j) (q j) a) a) / h j) l (𝓝 (-(x a * b / 3))) := by
  obtain ⟨C, B, _, _, hC⟩ := electricLink_coulomb_expansion
  let L := fun j ↦ width (k j) * h j
  let z := fun j ↦ edgeMid (h j) (p j) (q j) a
  let u := fun j ↦ electricLink (h j) (p j) (q j) a - coulombField (z j) a
  have hp : ∀ᶠ j in l, 0 < h j := hh.eventually self_mem_nhdsWithin
  have h₀ := hh.mono_right nhdsWithin_le_nhds
  have hw : Tendsto L l atTop := by
    refine tendsto_atTop_mono' l ?_ hL
    filter_upwards [hp] with j hj
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hj.le
  have hr : Tendsto (fun j ↦ separation (h j) (p j) (q j) + h j) l (𝓝 ‖x‖) := by
    simpa only [separation, add_zero] using hd.norm.add h₀
  have hz : Tendsto z l (𝓝 x) := by
    simpa only [z, edgeMid, zero_div, zero_smul, add_zero] using hd.add ((h₀.div_const 2).smul_const (axes a))
  have ha : Tendsto (fun j ↦ z j a) l (𝓝 (x a)) :=
    ((show Continuous (fun y : R3 ↦ y a) by fun_prop).tendsto _).comp hz
  have ht := (h₀.const_mul C).div (hr.pow 4) (by positivity)
  have hu := (((hr.pow 3).const_mul B).mul hb).div_atTop
    ((tendsto_pow_atTop (n := 2) (by decide)).comp hw)
  have he : Tendsto (fun j ↦ (u j + z j a / (3 * L j ^ 3)) / h j) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hv := ht.add hu
    rw [mul_zero, zero_div, add_zero] at hv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hv
    filter_upwards [hp, hd.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖)),
      hw.eventually (eventually_ge_atTop (16 * (‖x‖ + 1)))] with j hj h₁ h₂
    have hl : 0 < L j := mul_pos (width_pos _) hj
    have hdj : separation (h j) (p j) (q j) < L j / 16 := by unfold separation; linarith
    have hf := hC _ _ hj _ _ a hdj
    simp only [Function.comp_apply, Pi.div_apply, abs_div, abs_of_pos hj]
    unfold u
    rw [coulombField_apply]
    refine (div_le_div_of_nonneg_right hf hj.le).trans_eq ?_
    let t := separation (h j) (p j) (q j) + h j
    change (C * h j ^ 2 / t ^ 4 + B * t ^ 3 / L j ^ 5) / h j =
      C * h j / t ^ 4 + B * t ^ 3 * (h j * L j ^ 3)⁻¹ / L j ^ 2
    have ht' : 0 < t := add_pos_of_nonneg_of_pos (norm_nonneg _) hj
    field_simp
  have hv := he.sub ((ha.mul hb).div_const 3)
  rw [zero_sub] at hv
  refine hv.congr' ?_
  filter_upwards [hp] with j hj
  change (u j + z j a / (3 * L j ^ 3)) / h j - z j a * (h j * L j ^ 3)⁻¹ / 3 = u j / h j
  have hl : 0 < L j := mul_pos (width_pos _) hj
  field_simp
  ring

theorem electricLink_vertex_bias (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hb : Tendsto (fun j ↦ (h j * (width (k j) * h j) ^ 3)⁻¹) l (𝓝 b))
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) (a : Fin 3) :
    Tendsto (fun j ↦ (electricLink (h j) (p j) (q j) a -
      coulombField (grid (h j) (displacement (p j) (q j))) a) / h j)
      l (𝓝 ((‖x‖ ^ 2 - 3 * (x a) ^ 2) / (8 * π * ‖x‖ ^ 5) - x a * b / 3)) := by
  have ht := (coulombField_half_step hx hd hh a).add
    (electricLink_midpoint_bias hh hL hb p q hx hd a)
  rw [← sub_eq_add_neg] at ht
  refine ht.congr' (Eventually.of_forall fun j ↦ ?_)
  unfold edgeMid
  ring

theorem electricLink_vertex_not_second_order [l.NeBot] (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hb : Tendsto (fun j ↦ (h j * (width (k j) * h j) ^ 3)⁻¹) l (𝓝 b))
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) (a : Fin 3)
    (hn : (‖x‖ ^ 2 - 3 * (x a) ^ 2) / (8 * π * ‖x‖ ^ 5) ≠ x a * b / 3) :
    ¬ (fun j ↦ electricLink (h j) (p j) (q j) a -
      coulombField (grid (h j) (displacement (p j) (q j))) a) =O[l] fun j ↦ h j ^ 2 := by
  intro he
  have ht : (fun j ↦ h j ^ 2) =o[l] h := by
    refine (isLittleO_iff_tendsto fun j hj ↦ by simp [hj]).mpr ?_
    refine (hh.mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hh.eventually self_mem_nhdsWithin] with j hj
    change 0 < h j at hj
    field_simp
  exact sub_ne_zero.mpr hn (tendsto_nhds_unique (electricLink_vertex_bias hh hL hb p q hx hd a)
    (he.trans_isLittleO ht).tendsto_div_nhds_zero)

end SeedCore.V5.B8Delta

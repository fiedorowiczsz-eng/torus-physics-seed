import SeedCore.V5.Green.B8DeltaElectricVolume
import SeedCore.V5.Green.B8DeltaElectricBound

/-!
Arbitrary moving source and observer. With expanding physical periods
and mesh tending to zero the SEED field tends to the classical electric
field off the pole, in both coordinate and Euclidean vector form.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter Real
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {x : R3}

theorem electricLink_tendsto (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) (a : Fin 3) :
    Tendsto (fun j ↦ electricLink (h j) (p j) (q j) a) l (𝓝 (coulombField x a)) := by
  obtain ⟨C, D, _, _, hC⟩ := electricLink_coulomb_bound
  have hp : ∀ᶠ j in l, 0 < h j := hh.eventually self_mem_nhdsWithin
  have h₀ := hh.mono_right nhdsWithin_le_nhds
  have hw : Tendsto (fun j ↦ width (k j) * h j) l atTop := by
    refine tendsto_atTop_mono' l ?_ hL
    filter_upwards [hp] with j hj
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hj.le
  have hr : Tendsto (fun j ↦ separation (h j) (p j) (q j) + h j) l (𝓝 ‖x‖) := by
    simpa only [separation, add_zero] using hd.norm.add h₀
  have ht := ((h₀.pow 2).const_mul C).div (hr.pow 4) (by positivity)
  have hu := (hr.const_mul D).div_atTop ((tendsto_pow_atTop (n := 3) (by decide)).comp hw)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at ht
  have hz : Tendsto (fun j ↦ edgeMid (h j) (p j) (q j) a) l (𝓝 x) := by
    simpa only [edgeMid, zero_div, zero_smul, add_zero] using hd.add ((h₀.div_const 2).smul_const (axes a))
  have hg : Tendsto (fun j ↦ coulombField (edgeMid (h j) (p j) (q j) a) a)
      l (𝓝 (coulombField x a)) :=
    ((show Continuous (fun y : R3 ↦ y a) by fun_prop).tendsto _).comp
      ((coulombField_continuousAt hx).tendsto.comp hz)
  have he : Tendsto (fun j ↦ electricLink (h j) (p j) (q j) a -
      coulombField (edgeMid (h j) (p j) (q j) a) a) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hb := ht.add hu
    rw [add_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hb
    filter_upwards [hp, hd.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖)),
      hw.eventually (eventually_ge_atTop (16 * (‖x‖ + 1)))] with j hj h₁ h₂
    exact hC _ _ hj _ _ a (by unfold separation; linarith)
  simpa only [sub_add_cancel, zero_add] using he.add hg

theorem electro_lapGreen_coulomb_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) (a : Fin 3) :
    Tendsto (fun j ↦ electro (n := side (k j)) (lapGreen (neutralPoint (p j))) a (q j) / h j ^ 2)
      l (𝓝 (x a / (4 * π * ‖x‖ ^ 3))) := by
  rw [← coulombField_apply]
  exact electricLink_tendsto hh hL p q hx hd a

theorem electricVector_tendsto (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) :
    Tendsto (fun j ↦ electricVector (h j) (p j) (q j)) l (𝓝 (coulombField x)) := by
  have he : Tendsto (fun j a ↦ electricLink (h j) (p j) (q j) a) l
      (𝓝 (fun a ↦ coulombField x a)) :=
    tendsto_pi_nhds.mpr fun a ↦ electricLink_tendsto hh hL p q hx hd a
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).tendsto _).comp he

theorem electricVector_norm_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (p q : ∀ j, Cube (k j)) (hx : x ≠ 0)
    (hd : Tendsto (fun j ↦ grid (h j) (displacement (p j) (q j))) l (𝓝 x)) :
    Tendsto (fun j ↦ ‖electricVector (h j) (p j) (q j)‖) l (𝓝 (1 / (4 * π * ‖x‖ ^ 2))) := by
  rw [← coulombField_norm]
  exact (electricVector_tendsto hh hL p q hx hd).norm

end SeedCore.V5.B8Delta

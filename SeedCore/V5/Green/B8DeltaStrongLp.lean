import SeedCore.V5.Green.B8DeltaLp
import SeedCore.V5.Green.B8DeltaStrong

/-!
Convergence in the norm topology of the Lebesgue space itself, including
the sharp obstruction at the endpoint p = 3.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Filter
open scoped ENNReal Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {S : Set R3}

theorem memLp_cellPotential (k : ℕ) (h : ℝ) (p : ℝ≥0∞) :
    MemLp (cellPotential k h) p volume :=
  memLp_cellField h (scaledGreen h) p

theorem cellPotential_tendsto_Lp (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (hS : IsCompact S)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) (hTop : p ≠ ∞) (hp' : p.toReal < 3) :
    Tendsto (fun j ↦ ((memLp_cellPotential (k j) (h j) p).restrict S).toLp
      (cellPotential (k j) (h j))) l (𝓝 ((memLp_green_compact hS hp hTop hp').toLp green)) :=
  tendsto_toLp_of_integral_power hp hTop
    (fun j ↦ (memLp_cellPotential (k j) (h j) p).restrict S)
    (memLp_green_compact hS hp hTop hp')
    (cellPotential_power_limit hh hL hS (ENNReal.toReal_pos hp hTop) hp').2

theorem cellPotential_tendsto_L2 (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) (hS : IsCompact S) :
    Tendsto (fun j ↦ ((memLp_cellPotential (k j) (h j) 2).restrict S).toLp
      (cellPotential (k j) (h j))) l (𝓝 ((memLp_green_compact hS (p := 2)
        two_ne_zero ENNReal.ofNat_ne_top (by norm_num)).toLp green)) :=
  cellPotential_tendsto_Lp hh hL hS two_ne_zero ENNReal.ofNat_ne_top (by norm_num)

theorem cellPotential_not_L3 {R : ℝ} (hR : 0 < R) (k : ℕ) (h : ℝ) :
    ¬ MemLp (cellPotential k h - green) 3 (volume.restrict (ball (0 : R3) R)) := by
  intro hi
  have he := (memLp_cellField_sub_green_iff (k := k) h (scaledGreen h)
    hR (p := 3) (by norm_num) ENNReal.ofNat_ne_top).mp hi
  norm_num at he

theorem cellPotential_not_global_L2 (k : ℕ) (h : ℝ) :
    ¬ MemLp (cellPotential k h - green) 2 volume :=
  not_memLp_cellField_sub_green (k := k) h (scaledGreen h) two_ne_zero ENNReal.ofNat_ne_top

end SeedCore.V5.B8Delta

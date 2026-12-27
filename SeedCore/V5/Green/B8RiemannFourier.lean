import SeedCore.V5.Green.B8RiemannModes
import SeedCore.V5.Green.B8RiemannLimit

/-!
# The Green sum with its zero mode deleted

Both the usual uncentered indices and the torus characters give the same
quadrature as the centered sum. The result uses the full sequence N → ∞.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Riemann

open MeasureTheory Set Filter
open scoped Topology Real

/-- Physical Fourier sum with the zero residue excluded. -/
def fourierSum (N : ℕ) (x : Site) : ℂ :=
  (1 / (N : ℂ) ^ 3) * ∑ k : Grid N with (∃ i, (k i).val ≠ 0), mode x (raw k)

variable {N : ℕ}

theorem fourierSum_eq_erase (N : ℕ) [NeZero N] (x : Site) :
    fourierSum N x = (1 / (N : ℂ) ^ 3) *
      ∑ k ∈ (Finset.univ : Finset (Grid N)).erase 0, mode x (raw k) := by
  have he : (Finset.univ : Finset (Grid N)).filter (fun k => ∃ i, (k i).val ≠ 0) =
      Finset.univ.erase 0 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi⟩ rfl
      exact hi rfl
    · intro h
      by_contra! hz
      exact h (funext fun i => Fin.ext (hz i))
  rw [fourierSum, he]

set_option maxHeartbeats 600000 in
theorem fourierSum_eq_centered (N : ℕ) [NeZero N] (x : Site) :
    fourierSum N x = centeredSum N x := by
  have h0 : raw (0 : Grid N) = 0 := by
    funext i
    simp [raw_apply]
  have hadd := Finset.add_sum_erase (Finset.univ : Finset (Grid N))
    (fun k => mode x (raw k)) (Finset.mem_univ 0)
  rw [h0, mode_zero, zero_add] at hadd
  rw [fourierSum_eq_erase, hadd, centeredSum]
  exact congrArg (fun z : ℂ => 1 / (N : ℂ) ^ 3 * z)
    (Fintype.sum_equiv (Equiv.subRight (middle N)) (fun k => mode x (node k))
      (fun k => mode x (raw k)) (fun k => mode_node_raw k x)).symm

/-- Main pointwise Brillouin-zone limit in fixed lattice units. -/
theorem fourierSum_tendsto (x : Site) :
    Tendsto (fun N => fourierSum N x) atTop (𝓝 (infiniteGreen x)) := by
  refine (centeredSum_tendsto x).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  let : NeZero N := ⟨hn.ne'⟩
  exact (fourierSum_eq_centered N x).symm

/-- Fully expanded form of the pointwise Fourier limit. -/
theorem brillouin_limit (x : Site) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ) ^ 3) *
      ∑ k : Grid N with (∃ i, (k i).val ≠ 0),
        Complex.exp (↑(2 * π * ∑ i, ((k i).val : ℝ) / N * (x i : ℝ)) * Complex.I) /
          (↑(∑ i, 4 * Real.sin (π * ((k i).val / (N : ℝ))) ^ 2 : ℝ) : ℂ)) atTop
      (𝓝 (∫ ξ in zone, Complex.exp (↑(2 * π * ∑ i, ξ i * (x i : ℝ)) * Complex.I) /
        (↑(∑ i, 4 * Real.sin (π * ξ i) ^ 2 : ℝ) : ℂ))) := by
  simpa only [fourierSum, mode, wave, raw_apply, infiniteGreen, symbol] using fourierSum_tendsto x

/-- Character form of the finite-volume kernel. -/
def torusGreen (N : ℕ) [NeZero N] (y : Grid N) : ℂ :=
  (1 / (N : ℂ) ^ 3) * ∑ k ∈ (Finset.univ : Finset (Grid N)).erase 0,
    character k y / (eigenvalue k : ℂ)

theorem torusGreen_wrap (N : ℕ) [NeZero N] (x : Site) :
    torusGreen N (wrap N x) = fourierSum N x := by
  rw [fourierSum_eq_erase]
  simp only [torusGreen, mode, eigenvalue, wave_raw]

theorem torusGreen_tendsto (x : Site) :
    Tendsto (fun n : ℕ => torusGreen (n + 1) (wrap (n + 1) x)) atTop (𝓝 (infiniteGreen x)) := by
  simp only [torusGreen_wrap]
  exact (fourierSum_tendsto x).comp (tendsto_add_atTop_nat 1)

/-- For fixed spacing h, the inverse of the h⁻²-scaled operator carries h².
The source is one unit of Kronecker charge, without the density factor h⁻³. -/
theorem scaled_fourierSum_tendsto (h : ℝ) (x : Site) :
    Tendsto (fun N => (h : ℂ) ^ 2 * fourierSum N x) atTop
      (𝓝 ((h : ℂ) ^ 2 * infiniteGreen x)) :=
  (fourierSum_tendsto x).const_mul _

end SeedCore.V5.B8Riemann

end

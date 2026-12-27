import SeedCore.V5.Green.B8DeltaBridge
import SeedCore.V5.Green.B8DeltaGrid

/-!
The constant mode vanishes in expanding boxes. For a sampled compact
test, the discrete weak Poisson pairing then converges to the weak
free-space identity. No spectral or asymptotic premise is used.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter MeasureTheory Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {φ : R3 → ℝ}

/-- Sampled average, precisely the term removed on the periodic torus. -/
def gridMean (k : ℕ) (h : ℝ) (φ : R3 → ℝ) : ℝ :=
  (∑ i : Cube k, φ (grid h i)) / Fintype.card (Cube k)

theorem gridMean_tendsto (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j ↦ gridMean (k j) (h j) φ) l (𝓝 0) := by
  obtain ⟨R, hp, hs⟩ := compact_test_bound hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  have hc0 := (norm_nonneg _).trans (hC 0)
  have he : ∀ᶠ j in l, 0 < h j := hh.eventually self_mem_nhdsWithin
  have he' : ∀ᶠ j in l, h j ≤ 1 :=
    (hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos)
  have hw : Tendsto (fun j ↦ ((k j : ℝ) + 1) * h j) l atTop := by
    refine tendsto_atTop_mono' l ?_ hL
    filter_upwards [he] with j hj
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (k j)]) hj.le
  have hw3 : Tendsto (fun j ↦ (((k j : ℝ) + 1) * h j) ^ 3) l atTop :=
    (tendsto_pow_atTop (n := 3) (by decide)).comp hw
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (hw3.const_div_atTop ((2 * R + 3) ^ 3 * C))
  filter_upwards [he, he'] with j hj hj'
  exact grid_mean_bound (k j) hj hj' hp.le hs hc0 hC

/-- Discrete positive Laplacian acting on the samples of the test. -/
def gridPair (k : ℕ) (h : ℝ) (φ : R3 → ℝ) : ℝ :=
  latticePair (n := fun _ ↦ k + 1) h (neutralPoint (center k)) (φ ∘ grid h)

theorem gridPair_eq (k : ℕ) {h : ℝ} (hh : 0 < h) (φ : R3 → ℝ) :
    gridPair k h φ = φ 0 - gridMean k h φ := by
  unfold gridPair gridMean
  simpa only [Function.comp_apply, grid_center] using!
    latticePair_neutralPoint (n := side k) hh (center k) (φ ∘ grid h)

theorem gridPair_coulomb_limit (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j ↦ gridPair (k j) (h j) φ) l
      (𝓝 (∫ x, green x * (-(Δ φ x)))) := by
  rw [show (∫ x, green x * (-(Δ φ x))) = φ 0 from integral_green_neg_laplacian hφ hc]
  have he := (tendsto_const_nhds (x := φ 0)).sub (gridMean_tendsto hh hL hφ.continuous hc)
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hh.eventually self_mem_nhdsWithin] with j hj
  exact (gridPair_eq (k j) hj φ).symm

/-- A refinement of period (n+1)²+1 and mesh 1/(n+1). -/
theorem expanding_cube_parameters :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) ∧
    Tendsto (fun n : ℕ ↦ (((n + 1) ^ 2 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) atTop atTop := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  constructor
  · exact tendsto_nhdsWithin_iff.mpr ⟨hn.const_div_atTop 1,
      Eventually.of_forall fun n ↦ by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  · refine hn.congr' (Eventually.of_forall fun n ↦ ?_)
    push_cast
    field_simp

theorem gridPair_coulomb_diagonal (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n : ℕ ↦ gridPair ((n + 1) ^ 2) (1 / ((n : ℝ) + 1)) φ) atTop
      (𝓝 (∫ x, green x * (-(Δ φ x)))) :=
  gridPair_coulomb_limit (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 hφ hc

end SeedCore.V5.B8Delta

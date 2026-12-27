import SeedCore.V5.Green.B8DeltaOperator

/-!
Limit of the actual normalized SEED kernel paired with samples of
the *classical* positive Laplacian. This is stronger than pairing with
the discrete Laplacian because the inverse no longer cancels exactly.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter MeasureTheory Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R M : ℝ} {φ : R3 → ℝ}

/-- The defect in replacing the discrete test Laplacian by the classical one. -/
theorem sampledPotential_defect (k : ℕ) (hh : 0 < h) (φ : R3 → ℝ) :
    gridPair k h φ - sampledPotential k h (fun x ↦ -(Δ φ x)) =
      ∑ i : Cube k, pointGreen k i * stencilError h φ i := by
  have he := meshNewton_stencil_defect k h φ (center k)
  rw [grid_center, meshNewton_center k hh] at he
  rw [gridPair_eq k hh]
  exact he

/-- Uniform in the side length once the support is inside the box. -/
theorem sampledPotential_error (hh : 0 < h) (hh1 : h ≤ 1) (hp : 0 < R)
    (hL : R ≤ (↑(k / 2) : ℝ) * h) (hs : ∀ x, R ≤ ‖x‖ → φ x = 0)
    (hφ : ContDiff ℝ 4 φ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M) :
    |gridPair k h φ - sampledPotential k h (fun x ↦ -(Δ φ x))| ≤
      6 * (2 * R + 5) ^ 2 * M / 4 * h ^ 2 := by
  have he := meshNewton_error hh hh1 hp hL hs hφ hM0 hM (center k)
  rw [grid_center, meshNewton_center k hh] at he
  rw [gridPair_eq k hh, abs_sub_comm]
  exact he

/-- A full bound, including the removed constant mode. -/
theorem sampledPotential_coulomb_bound (hh : 0 < h) (hh1 : h ≤ 1) (hp : 0 < R)
    (hL : R ≤ (↑(k / 2) : ℝ) * h) (hs : ∀ x, R ≤ ‖x‖ → φ x = 0)
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ)
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    |sampledPotential k h (fun x ↦ -(Δ φ x)) - (∫ x, green x * (-(Δ φ x)))| ≤
      6 * (2 * R + 5) ^ 2 * M / 4 * h ^ 2 +
      ((2 * R + 3) ^ 3 * C) / ((((k : ℝ) + 1) * h) ^ 3) := by
  have he : (∫ x, green x * (-(Δ φ x))) = φ 0 :=
    integral_green_neg_laplacian (hφ.of_le (by norm_num)) hc
  have hu := meshNewton_coulomb_bound hh hh1 hp hL hs hφ hM0 hM hC (center k)
  rw [grid_center, meshNewton_center k hh] at hu
  rw [he]
  exact hu

variable {α : Type*} {l : Filter α} {K : α → ℕ} {d : α → ℝ}

/-- Simultaneous continuum and infinite-volume limit on the image of
the classical negative Laplacian of every C⁴ compact test. -/
theorem sampledPotential_coulomb_limit (hd : Tendsto d l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (K j : ℝ) * d j) l atTop)
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun j ↦ sampledPotential (K j) (d j) (fun x ↦ -(Δ φ x))) l
      (𝓝 (∫ x, green x * (-(Δ φ x)))) := by
  obtain ⟨R, hp, hs⟩ := compact_test_bound hc
  obtain ⟨M, hM0, hM⟩ := fourth_derivative_bound hφ hc
  have h₀ := hd.mono_right nhdsWithin_le_nhds
  have ht := gridPair_coulomb_limit hd hL (hφ.of_le (by norm_num)) hc
  have herr : Tendsto (fun j ↦ gridPair (K j) (d j) φ -
      sampledPotential (K j) (d j) (fun x ↦ -(Δ φ x))) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hb := (h₀.pow 2).const_mul (6 * (2 * R + 5) ^ 2 * M / 4)
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hb
    filter_upwards [hd.eventually self_mem_nhdsWithin, h₀.eventually (ge_mem_nhds one_pos),
      (half_width_tendsto hd hL).eventually (eventually_ge_atTop R)] with j hj hj1 hLj
    exact sampledPotential_error hj hj1 hp hLj hs hφ hM0 hM
  simpa only [sub_zero, sub_sub_cancel] using ht.sub herr

/-- A concrete diagonal without any asymptotic premise. -/
theorem sampledPotential_coulomb_diagonal (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n : ℕ ↦ sampledPotential ((n + 1) ^ 2) (1 / ((n : ℝ) + 1))
      (fun x ↦ -(Δ φ x))) atTop (𝓝 (∫ x, green x * (-(Δ φ x)))) :=
  sampledPotential_coulomb_limit (K := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 hφ hc

end SeedCore.V5.B8Delta

import SeedCore.V5.Green.B8DeltaLocal
import SeedCore.V5.Green.B8DeltaGridLimit
import SeedCore.V5.Green.B8DeltaStencil

/-!
The actual SEED inverse applied to sampled volume densities. The mean is
removed before solving. For data of the form −Δφ there is a uniform
second-order error on every vertex, with both boundary effects included.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h R M : ℝ} {φ : R3 → ℝ}

def sampledCharge (k : ℕ) (h : ℝ) (f : R3 → ℝ) : ScalarField (side k) :=
  fun i ↦ f (grid h i) - gridMean k h f

theorem sampledCharge_zero_mean (k : ℕ) (h : ℝ) (f : R3 → ℝ) :
    (∑ i, sampledCharge k h f i) = 0 := by
  have hn : (Fintype.card (Cube k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (∑ i : Cube k, (f (grid h i) - gridMean k h f)) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    gridMean, mul_div_cancel₀ _ hn, sub_self]

/-- Solves the rescaled equation with the sampled constant mode removed. -/
def meshNewton (k : ℕ) (h : ℝ) (f : R3 → ℝ) : ScalarField (side k) :=
  fun p ↦ h ^ 2 * lapGreen (sampledCharge k h f) p

theorem lap_meshNewton (k : ℕ) (h : ℝ) (f : R3 → ℝ) (p : Cube k) :
    lap (meshNewton k h f) p = h ^ 2 * sampledCharge k h f p := by
  have he := lap_lapGreen (sampledCharge_zero_mean k h f)
  conv_rhs => rw [← he]
  rw [lap_centered, lap_centered, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by unfold meshNewton; ring

theorem meshNewton_zero_mean (k : ℕ) (h : ℝ) (f : R3 → ℝ) :
    (∑ p, meshNewton k h f p) = 0 := by
  unfold meshNewton
  rw [← Finset.mul_sum, sum_lapGreen, mul_zero]

theorem chargeGreen_representation {ρ : ScalarField (side k)} (hρ : (∑ i, ρ i) = 0)
    (p : Cube k) : lapGreen ρ p = ∑ i, chargeGreen (m := k) p i * ρ i := by
  have he := lap_reciprocity (lapGreen ρ) (chargeGreen (m := k) p)
  rw [lap_lapGreen hρ, lap_chargeGreen] at he
  simpa only [neutralPoint, mul_sub, Finset.sum_sub_distrib, siteCharge_test,
    ← Finset.sum_mul, sum_lapGreen, zero_mul, sub_zero] using he

theorem meshNewton_eq (k : ℕ) (h : ℝ) (f : R3 → ℝ) (p : Cube k) :
    meshNewton k h f p = (∑ i : Cube k, chargeGreen (m := k) p i * f (grid h i)) * h ^ 2 := by
  rw [meshNewton, chargeGreen_representation (sampledCharge_zero_mean k h f), mul_comm]
  change (∑ i : Cube k, chargeGreen (m := k) p i *
    (f (grid h i) - gridMean k h f)) * h ^ 2 = _
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    chargeGreen_zero_mean, zero_mul, sub_zero]

theorem meshNewton_center (k : ℕ) (hh : 0 < h) (f : R3 → ℝ) :
    meshNewton k h f (center k) = sampledPotential k h f := by
  rw [meshNewton_eq, sampledPotential_eq k hh]
  rfl

theorem meshNewton_stencil_defect (k : ℕ) (h : ℝ) (φ : R3 → ℝ) (p : Cube k) :
    φ (grid h p) - gridMean k h φ - meshNewton k h (fun x ↦ -(Δ φ x)) p =
      ∑ i : Cube k, chargeGreen (m := k) p i * stencilError h φ i := by
  have he : (∑ i : Cube k, chargeGreen (m := k) p i * gridLap h φ i) =
      φ (grid h p) - gridMean k h φ := by
    have hu := latticePair_neutralPoint (n := side k) one_pos p (φ ∘ grid h)
    simpa only [latticePair, chargeGreen, gridLap, gridMean, one_pow,
      div_one, one_mul, Function.comp_apply] using! hu
  rw [← he, meshNewton_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by unfold stencilError; ring

/-- Uniform error after aligning the discrete means of the solutions. -/
theorem meshNewton_error (hh : 0 < h) (hh1 : h ≤ 1) (hp : 0 < R)
    (hL : R ≤ (↑(k / 2) : ℝ) * h) (hs : ∀ x, R ≤ ‖x‖ → φ x = 0)
    (hφ : ContDiff ℝ 4 φ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M)
    (p : Cube k) :
    |meshNewton k h (fun x ↦ -(Δ φ x)) p - (φ (grid h p) - gridMean k h φ)| ≤
      6 * (2 * R + 5) ^ 2 * M / 4 * h ^ 2 := by
  rw [abs_sub_comm, meshNewton_stencil_defect]
  have he := chargeGreen_local_bound p hh hh1 (show 0 ≤ R + 1 by positivity)
    (f := stencilError (k := k) h φ) (stencilError_support hh hh1 hL hs)
    (by positivity : 0 ≤ M * h ^ 4 / 4) (stencilError_bound hh hL hs hφ hM)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hh)).mp
  exact he.trans_eq (by ring)

/-- Uniform error with the finite-volume correction left in the inequality. -/
theorem meshNewton_coulomb_bound (hh : 0 < h) (hh1 : h ≤ 1) (hp : 0 < R)
    (hL : R ≤ (↑(k / 2) : ℝ) * h) (hs : ∀ x, R ≤ ‖x‖ → φ x = 0)
    (hφ : ContDiff ℝ 4 φ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖iteratedFDeriv ℝ 4 φ x‖ ≤ M)
    {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) (p : Cube k) :
    |meshNewton k h (fun x ↦ -(Δ φ x)) p - φ (grid h p)| ≤
      6 * (2 * R + 5) ^ 2 * M / 4 * h ^ 2 +
      ((2 * R + 3) ^ 3 * C) / ((((k : ℝ) + 1) * h) ^ 3) := by
  refine (abs_sub_le _ (φ (grid h p) - gridMean k h φ) _).trans
    (add_le_add (meshNewton_error hh hh1 hp hL hs hφ hM0 hM p) ?_)
  rw [sub_right_comm, sub_self, zero_sub, abs_neg]
  exact grid_mean_bound k hh hh1 hp.le hs ((norm_nonneg _).trans (hC 0)) hC

end SeedCore.V5.B8Delta

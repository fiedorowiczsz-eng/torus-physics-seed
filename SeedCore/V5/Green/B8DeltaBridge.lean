import SeedCore.V5.Green.B8DeltaLattice
import SeedCore.V5.Green.B8DeltaWeak

/-!
Comparison of the weak Poisson equations for the SEED lattice potential
and the free-space potential of the same charges. This does not identify
the values of the potentials at lattice nodes.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open MeasureTheory Laplacian Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {ι : Type*} [Fintype ι] {φ : R3 → ℝ}

/-- The superposition of free-space Coulomb potentials of finite point charges. -/
def coulombSum (P : ι → R3) (q : ι → ℝ) (x : R3) : ℝ :=
  ∑ i, q i * green (x - P i)

theorem integrable_coulombSum_test (P : ι → R3) (q : ι → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (fun x ↦ coulombSum P q x * (-(Δ φ x))) volume := by
  simp only [coulombSum, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ ↦
    (integrable_green_shift_neg_laplacian (P i) hφ hc).const_mul (q i)

theorem integral_coulombSum_test (P : ι → R3) (q : ι → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, coulombSum P q x * (-(Δ φ x))) = ∑ i, φ (P i) * q i := by
  simp only [coulombSum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, mul_comm]
    exact congrArg (· * q i) (integral_green_shift_neg_laplacian (P i) hφ hc)
  · exact fun i _ ↦ (integrable_green_shift_neg_laplacian (P i) hφ hc).const_mul (q i)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : ℝ}

/-- The two weak pairings are exactly equal for every neutral array. -/
theorem latticePair_coulombSum (hh : 0 < h) (P : Sites n → R3)
    {ρ : ScalarField n} (hρ : (∑ i, ρ i) = 0)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    latticePair h ρ (φ ∘ P) = ∫ x, coulombSum P ρ x * (-(Δ φ x)) := by
  rw [latticePair_eq hh hρ, integral_coulombSum_test P ρ hφ hc]
  rfl

/-- Single-charge comparison with the exact finite-volume correction. -/
theorem latticePair_coulomb_point (hh : 0 < h) (P : Sites n → R3) (p : Sites n)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    latticePair h (neutralPoint p) (φ ∘ P) =
      (∫ x, green (x - P p) * (-(Δ φ x))) -
        (∑ i, φ (P i)) / Fintype.card (Sites n) := by
  rw [latticePair_neutralPoint hh, show (∫ x, green (x - P p) * (-(Δ φ x))) = φ (P p)
    from integral_green_shift_neg_laplacian (P p) hφ hc]
  rfl

/-- The neutral dipole used by SEED agrees with the difference of the
two translated fundamental solutions when tested on the Laplacians. -/
theorem latticePair_coulomb_dipole (hh : 0 < h) (P : Sites n → R3) (p q : Sites n)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    latticePair h (dipole p q) (φ ∘ P) =
      ∫ x, (green (x - P p) - green (x - P q)) * (-(Δ φ x)) := by
  simp_rw [sub_mul]
  have hp : Integrable (fun x ↦ green (x - P p) * (-(Δ φ x))) volume :=
    integrable_green_shift_neg_laplacian (P p) hφ hc
  have hq : Integrable (fun x ↦ green (x - P q) * (-(Δ φ x))) volume :=
    integrable_green_shift_neg_laplacian (P q) hφ hc
  rw [integral_sub hp hq, latticePair_dipole hh]
  exact congrArg₂ (· - ·) (integral_green_shift_neg_laplacian (P p) hφ hc).symm
    (integral_green_shift_neg_laplacian (P q) hφ hc).symm

end SeedCore.V5.B8Delta

import SeedCore.L5_CoulombAndGreen

/-!
Physical normalization of the lattice pairing in SEED. The mesh spacing is
h, so the positive Laplacian is lap/h² and the potential of a unit point
charge is lapGreen/h. The cell volume is h³.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellTwoSpecies SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

abbrev side (m : ℕ) : Fin 3 → ℕ := fun _ ↦ m + 1
abbrev Tor (m : ℕ) := Sites (side m)

variable {n : Fin 3 → ℕ}

/-- The density of the localized spinor in the core. -/
def siteCharge (p : Sites n) : ScalarField n :=
  fun i ↦ diracDensity (localizedSpinor p i)

/-- The neutral source in the dipole formula of SEED. -/
def dipole (p q : Sites n) : ScalarField n := siteCharge p - siteCharge q

theorem siteCharge_eq (p i : Sites n) :
    siteCharge p i = if i = p then 1 else 0 :=
  diracDensity_localizedSpinor p i

theorem sum_siteCharge (p : Sites n) : (∑ i, siteCharge p i) = 1 :=
  sum_diracDensity_localizedSpinor p

theorem sum_dipole (p q : Sites n) : (∑ i, dipole p q i) = 0 := by
  simp only [dipole, Pi.sub_apply, Finset.sum_sub_distrib, sum_siteCharge, sub_self]

theorem siteCharge_test (p : Sites n) (ψ : ScalarField n) :
    (∑ i, ψ i * siteCharge p i) = ψ p := by
  simp [siteCharge_eq]

variable [∀ a, NeZero (n a)]

/-- A point source whose constant Fourier mode was removed. -/
def neutralPoint (p : Sites n) : ScalarField n :=
  fun i ↦ siteCharge p i - 1 / Fintype.card (Sites n)

theorem sum_neutralPoint (p : Sites n) : (∑ i, neutralPoint p i) = 0 := by
  have hn : (Fintype.card (Sites n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [neutralPoint, Finset.sum_sub_distrib, sum_siteCharge, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Weak action of the scaled lattice Laplacian of the scaled Green potential. -/
def latticePair (h : ℝ) (ρ ψ : ScalarField n) : ℝ :=
  ∑ i, h ^ 3 * (lapGreen ρ i / h) * (lap ψ i / h ^ 2)

theorem latticePair_eq {h : ℝ} (hh : 0 < h) {ρ : ScalarField n}
    (hρ : (∑ i, ρ i) = 0) (ψ : ScalarField n) :
    latticePair h ρ ψ = ∑ i, ψ i * ρ i := by
  calc
    _ = ∑ i, lapGreen ρ i * lap ψ i := by
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp
    _ = _ := by rw [lap_reciprocity, lap_lapGreen hρ]

theorem latticePair_dipole {h : ℝ} (hh : 0 < h) (p q : Sites n) (ψ : ScalarField n) :
    latticePair h (dipole p q) ψ = ψ p - ψ q := by
  rw [latticePair_eq hh (sum_dipole p q)]
  simp only [dipole, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, siteCharge_test]

theorem latticePair_neutralPoint {h : ℝ} (hh : 0 < h) (p : Sites n) (ψ : ScalarField n) :
    latticePair h (neutralPoint p) ψ =
      ψ p - (∑ i, ψ i) / Fintype.card (Sites n) := by
  rw [latticePair_eq hh (sum_neutralPoint p)]
  simp only [neutralPoint, mul_sub, Finset.sum_sub_distrib, siteCharge_test, ← Finset.sum_mul]
  ring

/-- Exact recovery of the original SEED energy normalization of a dipole. -/
theorem dipole_energy_latticePair {h : ℝ} (hh : 0 < h) (Q : ℝ) (p q : Sites n) :
    linkEnergy (electro (fun i ↦ Q * lapGreen (dipole p q) i)) =
      Q ^ 2 / 2 * latticePair h (dipole p q) (lapGreen (dipole p q)) := by
  rw [latticePair_dipole hh]
  exact (dipole_energy_green_formula Q p q).2

end SeedCore.V5.B8Delta

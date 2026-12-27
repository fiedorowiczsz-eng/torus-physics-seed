import SeedCore.V5.Green.B8DeltaSymmetry

/-!
Electrostatic interaction from the original SEED energy. All identities
here hold at finite volume. In particular the self energy is strictly
positive for a nontrivial cube, with a uniform lower bound.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {m : ℕ}

theorem chargeGreen_pair (p q : Tor m) :
    (∑ i, chargeGreen p i * neutralPoint q i) = chargeGreen p q := by
  simp only [neutralPoint, mul_sub, Finset.sum_sub_distrib, siteCharge_test,
    ← Finset.sum_mul, chargeGreen_zero_mean, zero_mul, sub_zero]

theorem chargeGreen_symm (p q : Tor m) : chargeGreen p q = chargeGreen q p := by
  rw [← chargeGreen_pair p q, ← chargeGreen_pair q p, ← lap_chargeGreen p,
    ← lap_chargeGreen q, lap_reciprocity]

theorem chargeGreen_energy (p : Tor m) :
    dotLinks (electro (chargeGreen p)) (electro (chargeGreen p)) = chargeGreen p p := by
  rw [integration_by_parts]
  change (∑ i, chargeGreen p i * lap (chargeGreen p) i) = _
  rw [lap_chargeGreen, chargeGreen_pair]

theorem chargeGreen_edge_sq (p : Tor m) (a : Fin 3) (i : Tor m) :
    (electro (chargeGreen p) a i) ^ 2 ≤ chargeGreen p p := by
  let D := electro (chargeGreen p)
  rw [← chargeGreen_energy, dotLinks, sq]
  change D a i * D a i ≤ ∑ b, ∑ j, D b j * D b j
  refine le_trans ?_ (Finset.single_le_sum (f := fun b ↦ ∑ j, D b j * D b j)
    (fun b _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun j ↦ D a j * D a j)
    (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)

/-- The unscaled diagonal stays away from zero as the torus grows. -/
theorem chargeGreen_diagonal_lower (hm : 0 < m) (p : Tor m) :
    1 / 144 ≤ chargeGreen p p := by
  have hn : (2 : ℝ) ≤ Fintype.card (Tor m) := by
    have hc : Fintype.card (Tor m) = (m + 1) ^ 3 := by simp [Tor, Sites, side]
    rw [hc]
    have h : (2 : ℕ) ^ 3 ≤ (m + 1) ^ 3 := by gcongr; omega
    exact_mod_cast (show 2 ≤ (m + 1) ^ 3 by omega)
  have he : 1 / 2 ≤ lap (chargeGreen p) p := by
    rw [lap_chargeGreen, neutralPoint, siteCharge_eq, ite_eq_left rfl]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hn]
  by_contra! h
  have hs (a : Fin 3) (i : Tor m) : |electro (chargeGreen p) a i| < 1 / 12 := by
    have hsq := (chargeGreen_edge_sq p a i).trans_lt h
    rw [abs_lt]
    constructor <;> nlinarith
  have hl (a : Fin 3) : diff a (electro (chargeGreen p) a) p < 1 / 6 := by
    rw [diff]
    linarith [(abs_lt.mp (hs a p)).2, (abs_lt.mp (hs a (before a p))).1]
  have hu : lap (chargeGreen p) p < 1 / 2 := by
    unfold lap divergence
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ ↦ hl a)).trans_eq ?_
    norm_num
  exact he.not_gt hu

theorem lapGreen_dipole (p q : Tor m) :
    lapGreen (dipole p q) = chargeGreen p - chargeGreen q := by
  symm
  apply lapGreen_unique
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, chargeGreen_zero_mean, sub_zero]
  · have he : lap (chargeGreen p - chargeGreen q) =
        lap (chargeGreen p) - lap (chargeGreen q) := by
      funext i
      rw [Pi.sub_apply, lap_centered, lap_centered, lap_centered, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.sub_apply]; ring
    rw [he, lap_chargeGreen, lap_chargeGreen]
    funext i
    simp only [Pi.sub_apply, neutralPoint, dipole]
    ring

/-- Original energy in physical units, before removing self energies. -/
def dipoleEnergy (h Q : ℝ) (p q : Tor m) : ℝ :=
  linkEnergy (electro (fun i ↦ Q * lapGreen (dipole p q) i)) / h

def selfEnergy (h Q : ℝ) (p : Tor m) : ℝ := Q ^ 2 / 2 * (chargeGreen p p / h)

/-- The interaction is precisely the cross term after subtracting the two
diagonal contributions. -/
theorem dipole_interaction (h Q : ℝ) (p q : Tor m) :
    dipoleEnergy h Q p q - selfEnergy h Q p - selfEnergy h Q q =
      -(Q ^ 2) * (chargeGreen p q / h) := by
  have he : linkEnergy (electro (fun i ↦ Q * lapGreen (dipole p q) i)) =
      Q ^ 2 / 2 * (lapGreen (dipole p q) p - lapGreen (dipole p q) q) :=
    (dipole_energy_green_formula Q p q).2
  rw [dipoleEnergy, he, lapGreen_dipole, Pi.sub_apply, Pi.sub_apply,
    chargeGreen_symm q p, selfEnergy, selfEnergy]
  ring

end SeedCore.V5.B8Delta

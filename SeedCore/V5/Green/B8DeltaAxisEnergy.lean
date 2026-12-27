import SeedCore.V5.Green.B8DeltaEnergy
import Mathlib.Analysis.Real.Sqrt

/-!
The energy of one second difference is dominated by that of the
full SEED Laplacian. This estimate is uniform over all cube widths,
including the repeated neighbors of the two-site cycle.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ}

def axisLap (a : Fin 3) (u : Tor k → ℝ) : Tor k → ℝ := diff a (electro u a)

theorem axisLap_eq (a : Fin 3) (u : Tor k → ℝ) (i : Tor k) :
    axisLap a u i = 2 * u i - u (after a i) - u (before a i) := by
  simp only [axisLap, diff, electro, after_before_node]
  ring

theorem axisLap_sum (u : Tor k → ℝ) (i : Tor k) : lap u i = ∑ a, axisLap a u i := rfl

theorem axisLap_parts (a : Fin 3) (u v : Tor k → ℝ) :
    (∑ i, u i * axisLap a v i) = ∑ i, electro u a i * electro v a i := by
  have he : (∑ i, u (after a i) * electro v a i) =
      ∑ i, u i * electro v a (before a i) := by
    rw [← Equiv.sum_comp (translation (n := side k) a).symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change u (after a (before a i)) * electro v a (before a i) = _
    rw [after_before_node]
  simp only [axisLap, diff, mul_sub, Finset.sum_sub_distrib]
  rw [← he, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold electro; ring

theorem axisLap_reciprocity (a : Fin 3) (u v : Tor k → ℝ) :
    (∑ i, u i * axisLap a v i) = ∑ i, v i * axisLap a u i := by
  rw [axisLap_parts, axisLap_parts]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem axisLap_mixed_energy (a : Fin 3) (u : Tor k → ℝ) :
    (∑ i, lap u i * axisLap a u i) = ∑ b, ∑ i, electro (electro u a) b i ^ 2 := by
  have he : electro (lap u) a = lap (electro u a) := by
    funext i
    rw [lap_electro_component, electro]
    ring
  rw [axisLap_parts, he]
  have hi := integration_by_parts (electro u a) (electro (electro u a))
  rw [dotLinks] at hi
  simp only [sq]
  refine Eq.trans ?_ hi.symm
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem axisLap_square_energy (a : Fin 3) (u : Tor k → ℝ) :
    (∑ i, axisLap a u i ^ 2) = ∑ i, electro (electro u a) a i ^ 2 := by
  rw [← Equiv.sum_comp (translation (n := side k) a) (fun i ↦ axisLap a u i ^ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (electro u a (after a i) - electro u a (before a (after a i))) ^ 2 = _
  rw [before_after_node]
  exact (neg_sq _).symm

theorem axisLap_energy_le (a : Fin 3) (u : Tor k → ℝ) :
    (∑ i, axisLap a u i ^ 2) ≤ ∑ i, lap u i ^ 2 := by
  have he : (∑ i, axisLap a u i ^ 2) ≤ ∑ i, lap u i * axisLap a u i := by
    rw [axisLap_mixed_energy, axisLap_square_energy]
    exact Finset.single_le_sum (f := fun b ↦ ∑ i, electro (electro u a) b i ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hi : 0 ≤ ∑ i, (lap u i - axisLap a u i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum] at hi
  linarith

end SeedCore.V5.B8Delta

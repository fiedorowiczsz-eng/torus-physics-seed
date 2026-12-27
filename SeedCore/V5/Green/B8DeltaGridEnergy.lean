import SeedCore.V5.Green.B8DeltaAxisEnergy
import SeedCore.V5.Green.B8DeltaGrid

/-!
Volume-weighted grid L² estimates for a defect that is a sum of
directional second differences. Testing against the inverse of the
error costs no inverse powers of the mesh width.
-/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen Real

namespace SeedCore.V5.B8Delta

variable {k : ℕ} {h C : ℝ} {z : Cube k → ℝ} {e : Fin 3 → Cube k → ℝ}

def meshL2 (h : ℝ) (u : Cube k → ℝ) := √(h ^ 3 * ∑ i, u i ^ 2)

theorem meshL2_nonneg (h : ℝ) (u : Cube k → ℝ) : 0 ≤ meshL2 h u := sqrt_nonneg _

theorem meshL2_sq (hh : 0 < h) (u : Cube k → ℝ) :
    meshL2 h u ^ 2 = h ^ 3 * ∑ i, u i ^ 2 := Real.sq_sqrt (by positivity)

theorem meshL2_pair (hh : 0 < h) (u v : Cube k → ℝ) :
    h ^ 3 * ∑ i, u i * v i ≤ meshL2 h u * meshL2 h v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (meshL2_nonneg _ _) (meshL2_nonneg _ _))
  rw [mul_pow, mul_pow, meshL2_sq hh, meshL2_sq hh]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)
    (sq_nonneg _)).trans_eq ?_
  ring

theorem meshL2_axisLap (hh : 0 < h) (u : Cube k → ℝ) (a : Fin 3) :
    meshL2 h (axisLap (k := k) a u) ≤ meshL2 h (lap (n := side k) u) :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (axisLap_energy_le a u) (by positivity))

theorem grid_defect_energy (hz : (∑ i, z i) = 0)
    (he : ∀ i, lap (n := side k) z i = ∑ a, axisLap (k := k) a (e a) i) :
    (∑ i, z i ^ 2) = ∑ a, ∑ i, e a i * axisLap (k := k) a (lapGreen z) i := by
  have ht := lap_reciprocity (n := side k) z (lapGreen z)
  rw [lap_lapGreen hz] at ht
  simp only [← sq, he, Finset.mul_sum] at ht
  rw [ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ axisLap_reciprocity a _ _

theorem meshL2_defect_bound (hh : 0 < h) (hz : (∑ i, z i) = 0)
    (he : ∀ i, lap (n := side k) z i = ∑ a, axisLap (k := k) a (e a) i)
    (hb : ∀ a, meshL2 h (e a) ≤ C) :
    meshL2 h z ≤ 3 * C := by
  have hc := (meshL2_nonneg _ _).trans (hb 0)
  by_cases hn : meshL2 h z = 0
  · rw [hn]
    positivity
  have hp := lt_of_le_of_ne (meshL2_nonneg h z) (Ne.symm hn)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← sq, meshL2_sq hh z, grid_defect_energy hz he, Finset.mul_sum]
  calc
    _ ≤ ∑ _a : Fin 3, C * meshL2 h z := by
      refine Finset.sum_le_sum fun a _ ↦ (meshL2_pair hh (e a) _).trans ?_
      refine mul_le_mul (hb a) ?_ (meshL2_nonneg _ _) hc
      have ha := meshL2_axisLap (k := k) hh (lapGreen z) a
      rwa [lap_lapGreen hz] at ha
    _ = _ := by simp [nsmul_eq_mul]; ring

end SeedCore.V5.B8Delta

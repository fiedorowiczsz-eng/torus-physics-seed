import SeedCore.V5.Green.B8DeltaGlobal
import SeedCore.V5.Green.B8DeltaGrid

/-! Translation covariance and the exact SEED convention on nonneutral data. -/

set_option autoImplicit false

noncomputable section

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen

namespace SeedCore.V5.B8Delta

variable {m : ℕ}

theorem shift_before (v i : Tor m) (a : Fin 3) :
    v + before a i = before a (v + i) := by
  funext b
  by_cases hab : b = a
  · subst b
    simp [before, add_sub_assoc]
  · simp [before, hab]

theorem lap_shift (v i : Tor m) (u : Tor m → ℝ) :
    lap (n := side m) (fun j ↦ u (v + j)) i = lap (n := side m) u (v + i) := by
  rw [lap_centered, lap_centered]
  simp only [shift_after, shift_before]

/-- The nonneutral point source is sent to zero by the SEED convention. -/
theorem lapGreen_siteCharge_zero {m : ℕ} (p : Tor m) :
    lapGreen (siteCharge p) = 0 := by
  unfold lapGreen
  rw [dite_eq_right (by rw [sum_siteCharge]; exact one_ne_zero)]

theorem chargeGreen_translation {m : ℕ} (p q v : Tor m) :
    chargeGreen (v + p) (v + q) = chargeGreen p q := by
  have he : (fun i ↦ chargeGreen (v + p) (v + i)) = chargeGreen p := by
    apply lapGreen_unique
    · exact (Equiv.sum_comp (Equiv.addLeft v) (chargeGreen (v + p))).trans
        (chargeGreen_zero_mean (v + p))
    · funext i
      rw [lap_shift, lap_chargeGreen]
      simp only [neutralPoint, siteCharge_eq, add_right_inj]
  exact congrFun he q

/-- Centered displacement representative for arbitrary pairs of sites. -/
def displacement {k : ℕ} (p q : Cube k) := center k - p + q

end SeedCore.V5.B8Delta

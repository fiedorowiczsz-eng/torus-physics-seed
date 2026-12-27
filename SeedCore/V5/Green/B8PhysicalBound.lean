import SeedCore.V5.Green.B8PhysicalGreen

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



variable {h R : ℝ} {x : X} {N : ℕ}

theorem in_box (hh : 0 < h) (hl : h ≤ 1) (hx : ‖x‖ ≤ R)
    (hv : 2*(R+1) ≤ (((N+1:ℕ):ℝ)*h)) :
    siteAt h (fun i => x i) ∈ box (N+1) := by
  intro i
  have hc : |x i| ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have he := siteAt_error (fun j => x j) hh i
  let z := (siteAt h (fun j => x j) i:ℝ)
  change |h*z - x i| ≤ h at he
  have ht := abs_sub_le (h*z) (x i) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos hh] at ht
  change |z| ≤ _
  apply le_of_mul_le_mul_left _ hh
  linarith

def majorant := 2*kernelConstant + (2049 + 124*π) + 1/(4*π)

theorem majorant_pos : 0 < majorant := by unfold majorant kernelConstant; positivity

theorem point_bound (hh : 0 < h) (hl : h ≤ 1) (hx : ‖x‖ ≤ R)
    (hv : 2*(R+1) ≤ (((N+1:ℕ):ℝ)*h)) (hn : 4 ≤ ((N+1:ℕ):ℝ)) :
    ‖cell N h x - coulomb x‖ * ‖x‖ ≤ majorant := by
  let u := siteAt h (fun i => x i)
  let m := ((N+1:ℕ):ℝ)
  let c := 2049+124*π
  have hm : 0 < m := by unfold m; positivity
  have hc : 0 < c := by unfold c; positivity
  let v := lapGreen (n := cube (N+1)) (charge (N+1)) (wrap (N+1) u)
  have ha : |v - (infiniteGreen u).re| ≤ c/m :=
    lapGreen_uniform_error hn (in_box hh hl hx hv)
  have he : |v| ≤ |(infiniteGreen u).re| + c/m := by
    linarith [abs_sub_abs_le_abs_sub v (infiniteGreen u).re]
  have hi : |(infiniteGreen u).re| * ‖x‖ ≤ 2*kernelConstant*h := by
    refine (mul_le_mul_of_nonneg_left (sampled_norm hh x) (abs_nonneg _)).trans ?_
    have hj := mul_le_mul_of_nonneg_right (infinite_bound u) hh.le
    change |(infiniteGreen u).re| * (2*h*(1+radius u)) ≤ _
    linarith
  have hv' : c/m * ‖x‖ ≤ c*h := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (show ‖x‖ ≤ h*m by unfold m; linarith [norm_nonneg x]) hc.le
  have hg : |cell N h x| * ‖x‖ ≤ 2*kernelConstant + c := by
    change |v/h| * ‖x‖ ≤ _
    rw [abs_div,abs_of_pos hh,div_mul_eq_mul_div,div_le_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_right he (norm_nonneg x)]
  have hw : |coulomb x| * ‖x‖ ≤ 1/(4*π) := by
    rw [coulomb,abs_of_nonneg (by positivity)]
    by_cases hz : x = 0
    · simp [hz]; positivity
    · have hnx := norm_pos_iff.mpr hz
      exact le_of_eq (by field_simp)
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (norm_nonneg _)).trans
    (by rw [add_mul]; exact add_le_add hg hw)

end SeedCore.V5.B8PhysicalGreen

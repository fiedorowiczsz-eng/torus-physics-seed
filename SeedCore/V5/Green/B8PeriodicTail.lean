import SeedCore.V5.Green.B8PeriodDistance
import SeedCore.V5.Green.B8PotentialTail

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



variable {f : X → ℝ} {h B R : ℝ} {N : ℕ} {x : X}

theorem norm_two {z : X} {M : ℝ} (hb : ∀ i, |z i| ≤ M) : ‖z‖ ≤ 2*M := by
  have hm := (abs_nonneg _).trans (hb 0)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hi (i : Fin 3) := sq_le_sq.mpr ((hb i).trans (le_abs_self _))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg M]

def farConstant := kernelConstant + (2049 + 124*π)

theorem far_cell (hh : 0 < h) (hn : 4 ≤ ((N+1:ℕ):ℝ))
    (hr : 0 < R) (hl : R ≤ (((N+1:ℕ):ℝ)*h)) (hx : Centered N h x) (y : X)
    (hu : 2*(R+‖y‖) ≤ ‖x‖) : |cell N h (x-y)| ≤ farConstant / R := by
  let z := siteAt h (fun a => (x-y) a)
  let u := reduce N z
  have hi : R ≤ h*(1+radius u) := by
    have hg := norm_two (local_coordinate hh hx y)
    change ‖x‖ ≤ 2 * (h*(1+radius u) + ‖y‖) at hg
    linarith
  let m := ((N+1:ℕ):ℝ)
  let K := lapGreen (n := cube (N+1)) (charge (N+1))
  let C := 2049+124*π
  have hm : 0 < m := by unfold m; positivity
  have hc : 0 < C := by unfold C; positivity
  have he : |K (wrap (N+1) u) - (infiniteGreen u).re| ≤ C/m :=
    lapGreen_uniform_error hn (reduced _ _)
  have he' : |K (wrap (N+1) u)| ≤ |(infiniteGreen u).re| + C/m :=
    by linarith [abs_sub_abs_le_abs_sub (K (wrap (N+1) u)) (infiniteGreen u).re]
  have ha : |(infiniteGreen u).re| * R ≤ kernelConstant * h := by
    have hj := mul_le_mul_of_nonneg_left hi (abs_nonneg (infiniteGreen u).re)
    linarith [mul_le_mul_of_nonneg_right (infinite_bound u) hh.le]
  have hb : (C/m) * R ≤ C*h := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    change R ≤ m*h at hl
    linarith [mul_le_mul_of_nonneg_left hl hc.le]
  change |K (wrap (N+1) z) / h| ≤ _
  rw [← same_site N z,abs_div,abs_of_pos hh,div_le_div_iff₀ hh hr]
  change |K (wrap (N+1) u)| * R ≤ (kernelConstant + C) * h
  linarith [mul_le_mul_of_nonneg_right he' hr.le]

theorem lattice_far (hf : Integrable f) (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ B)
    (hh : 0 < h) (hn : 4 ≤ ((N+1:ℕ):ℝ)) (hr : 0 < R)
    (hl : R ≤ (((N+1:ℕ):ℝ)*h)) (hx : Centered N h x) (hu : 2*(R+B) ≤ ‖x‖) :
    |potential (cell N h) f x| ≤ farConstant / R * ∫ y, ‖f y‖ := by
  apply far_bound hf hs
  intro y hy
  exact far_cell hh hn hr hl hx y (by linarith)

end SeedCore.V5.B8PhysicalGreen

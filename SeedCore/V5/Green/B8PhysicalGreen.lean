import SeedCore.V5.Green.B8RiemannContinuum
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real

abbrev X := EuclideanSpace ℝ (Fin 3)

/-- The neutralized one-site kernel on the physical lattice. Each half-open
cell of side h carries its lower left value, with periodic wrap. -/
def cell (N : ℕ) (h : ℝ) (x : X) :=
  lapGreen (n := cube (N+1)) (charge (N+1))
    (wrap (N+1) (siteAt h (fun i => x i))) / h

def coulomb (x : X) := 1 / (4 * π * ‖x‖)

variable {h R : ℝ} {x : X} {N : ℕ}

theorem cell_measurable (N : ℕ) (h : ℝ) : Measurable (cell N h) := by
  let g : X → Site := fun x => siteAt h (fun i => x i)
  have hg : Measurable g := Measurable.of_eval fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.div_const h).floor
  let f : Site → ℝ := fun z => lapGreen (n := cube (N+1)) (charge (N+1)) (wrap (N+1) z) / h
  exact (measurable_of_countable f).comp hg

theorem euclidean (x : X) : physicalRadius (fun i => x i) = ‖x‖ := by
  rw [physicalRadius,← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]

theorem lattice_lower {u : Site} (hu : u ≠ 0) : 1 ≤ radius u := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
  have hh : (1:ℤ) ≤ |u i| := by have := abs_pos.mpr hi; omega
  exact (show 1 ≤ |(u i:ℝ)| by exact_mod_cast hh).trans (radius_coordinate _ _)

def kernelConstant := 62 * π + ‖infiniteGreen 0‖

theorem infinite_bound (u : Site) :
    (1+radius u) * |(infiniteGreen u).re| ≤ kernelConstant := by
  by_cases hu : u = 0
  · subst u
    simp only [radius,Pi.zero_apply,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,Finset.sum_const_zero,Real.sqrt_zero,add_zero,one_mul]
    exact (Complex.abs_re_le_norm _).trans (le_add_of_nonneg_left (by positivity))
  · have hl := lattice_lower hu
    have hh := infiniteGreen_scaled_bound (x := u) (by linarith)
    rw [heatMass_eq] at hh
    unfold kernelConstant
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by linarith :
      0 ≤ 1 + radius u)).trans (by nlinarith [norm_nonneg (infiniteGreen 0), norm_nonneg (infiniteGreen u)])

theorem sampled_norm (hh : 0 < h) (x : X) :
    ‖x‖ ≤ 2*h*(1+radius (siteAt h (fun i => x i))) := by
  let u := siteAt h (fun i => x i)
  have hr : 0 ≤ radius u := Real.sqrt_nonneg _
  have hx (i : Fin 3) : |x i| ≤ h * (1+radius u) := by
    have h₁ := siteAt_error (fun i => x i) hh i
    change |h * (u i:ℝ) - x i| ≤ h at h₁
    have h₂ := mul_le_mul_of_nonneg_left (radius_coordinate u i) hh.le
    rw [← abs_of_pos hh,← abs_mul] at h₂
    have ht := abs_sub_le (x i) (h*(u i:ℝ)) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    rw [abs_of_pos hh] at h₂
    linarith
  have h₃ : ‖x‖^2 ≤ ∑ _ : Fin 3, (h*(1+radius u))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((hx i).trans (le_abs_self _))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₃
  change ‖x‖ ≤ 2*h*(1+radius u)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  exact h₃.trans (by nlinarith [sq_nonneg (h*(1+radius u))])

end SeedCore.V5.B8PhysicalGreen

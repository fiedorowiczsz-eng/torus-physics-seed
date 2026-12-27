import SeedCore.V5.Green.B8FromLattice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian Metric

def shrink (f : X → ℝ) (x : X) := f ((2:ℝ) • x)

theorem shrink_lap {f : X → ℝ} (hf : ContDiff ℝ 2 f) (x : X) :
    Δ (shrink f) x = 4 * Δ f ((2:ℝ) • x) := by
  have he : fderiv ℝ (shrink f) = fun y => (2:ℝ) • fderiv ℝ f ((2:ℝ) • y) := by
    funext y
    unfold shrink
    rw [fderiv_comp_smul]
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f ((2:ℝ) • y)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _).comp x (by fun_prop)
  rw [← second_sum,← second_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [second,he,fderiv_fun_const_smul hd,fderiv_comp_smul,second]
  simp only [smul_apply,smul_eq_mul]
  ring

theorem floor_same {x h : ℝ} (hh : 0 < h) (hx : |2*x| < h) :
    ⌊(2*x)/h⌋ = ⌊x/h⌋ := by
  rw [abs_lt] at hx
  rcases le_total 0 x with hp|hn
  · have he (y : ℝ) (h₁ : 0 ≤ y) (h₂ : y < h) : ⌊y/h⌋ = 0 := by
      rw [Int.floor_eq_iff,Int.cast_zero,zero_add]
      exact ⟨div_nonneg h₁ hh.le,(div_lt_one hh).mpr h₂⟩
    rw [he _ (by linarith) hx.2,he _ hp (by linarith)]
  · rcases hn.eq_or_lt with hz|hz
    · simp [hz]
    have he (y : ℝ) (h₁ : -h < y) (h₂ : y < 0) : ⌊y/h⌋ = -1 := by
      rw [Int.floor_eq_iff,Int.cast_neg,Int.cast_one,neg_add_cancel,le_div_iff₀ hh,
        div_lt_iff₀ hh]
      constructor <;> linarith
    rw [he _ hx.1 (by linarith),he _ (by linarith) hz]

theorem same_cell (N : ℕ) {h : ℝ} (hh : 0 < h) {x : X} (hx : ‖(2:ℝ) • x‖ < h) :
    cell N h ((2:ℝ) • x) = cell N h x := by
  have he : siteAt h (fun i => ((2:ℝ) • x) i) = siteAt h (fun i => x i) := by
    funext i
    exact floor_same hh ((PiLp.norm_apply_le ((2:ℝ) • x) i).trans_lt hx)
  rw [cell,cell,he]

/-- At fixed grid spacing a test localized inside the first ring of
cells cannot have the correct scale invariance under dilation. -/
theorem wrong_scale (N : ℕ) {h : ℝ} (hh : 0 < h) {f : X → ℝ} (hf : ContDiff ℝ 2 f)
    (hs : ∀ x, Δ f x ≠ 0 → ‖x‖ < h) :
    potential (cell N h) (fun x => -Δ (shrink f) x) 0 =
      (1/2) * potential (cell N h) (fun x => -Δ f x) 0 := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x : X => cell N h x * (-Δ f (0-x))) 2 (hR := by norm_num)
  rw [show Module.finrank ℝ X = 3 by simp [X],smul_eq_mul] at he
  unfold potential
  refine Eq.trans ?_ (show 4*(∫ x, cell N h ((2:ℝ) • x) * (-Δ f (0-(2:ℝ) • x))) = _ by
    rw [he]; ring)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [shrink_lap hf,smul_sub,smul_zero]
  by_cases hz : Δ f (0 - (2:ℝ) • x) = 0
  · rw [hz]; ring
  · have hi := hs _ hz
    rw [zero_sub,norm_neg] at hi
    rw [same_cell N hh hi]
    ring

end SeedCore.V5.B8PhysicalGreen

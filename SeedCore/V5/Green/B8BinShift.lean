import SeedCore.V5.Green.B8SingleGrid

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
variable {N : ℕ} {h : ℝ} {f : X → ℝ}

theorem bin_shift (N : ℕ) (hh : 0 < h) (z : Site) (x : X) :
    bin N h (x + position h z) = bin N h x + wrap (N+1) z := by
  have he : siteAt h (fun i => -((x + position h z) i)) =
      (0 - z) + siteAt h (fun i => -(x i)) := by
    funext i
    change ⌊-(x i + h * (z i:ℝ)) / h⌋ = 0 - z i + ⌊-x i / h⌋
    rw [show -(x i + h * (z i:ℝ)) / h = ((0 - z i : ℤ) : ℝ) + -x i / h by
      push_cast; field_simp; ring,Int.floor_intCast_add]
  rw [bin,he,wrap_add,wrap_sub,wrap_zero,bin]
  abel

theorem density_shift (N : ℕ) (hh : 0 < h) (z : Site) (v : Grid (N+1)) :
    density N h (fun x => f (x + position h z)) v = density N h f (v + wrap (N+1) z) := by
  unfold density
  rw [← integral_add_right_eq_self (part N h (v + wrap (N+1) z) f) (position h z)]
  simp only [part,bin_shift N hh,add_left_inj]

theorem density_diff (N : ℕ) (hh : 0 < h) (z : Site) (v : Grid (N+1)) :
    density N h (fun x => f (x - position h z)) v = density N h f (v - wrap (N+1) z) := by
  have he : position h (0-z) = -position h z := by ext i; simp [position]
  have ht := density_shift (f := f) N hh (0-z) v
  rw [he,wrap_sub,wrap_zero,zero_sub] at ht
  simpa only [sub_eq_add_neg] using ht

def term (h : ℝ) (f : X → ℝ) (x : X) (i : Fin 3) : ℝ :=
  (2 * f x - f (x + position h (axis i)) - f (x - position h (axis i))) / h^2

def diffOp (h : ℝ) (f : X → ℝ) (x : X) := ∑ i, term h f x i

theorem term_int (hf : Integrable f) (h : ℝ) (i : Fin 3) :
    Integrable (fun x => term h f x i) := by
  simp only [term,sub_eq_add_neg (a := (_ : X))]
  exact (((hf.const_mul 2).sub (hf.comp_add_right _)).sub (hf.comp_add_right _)).div_const _

theorem diff_int (hf : Integrable f) (h : ℝ) : Integrable (diffOp h f) :=
  integrable_finsetSum _ fun i _ => term_int hf h i

theorem density_term (hf : Integrable f) (N : ℕ) (hh : 0 < h) (i : Fin 3) (v : Grid (N+1)) :
    density N h (fun x => term h f x i) v =
    (2*density N h f v - density N h f (v + wrap (N+1) (axis i)) -
      density N h f (v - wrap (N+1) (axis i))) / h^2 := by
  let d := position h (axis i)
  have he : part N h v (fun x => term h f x i) = fun x =>
      (2 * part N h v f x - part N h v (fun y => f (y+d)) x -
        part N h v (fun y => f (y-d)) x) / h^2 := by
    funext x
    by_cases hz : v = bin N h x <;> simp [part,term,hz,d]
  have hi := (part_integrable hf N h v).const_mul 2
  have hj := part_integrable (hf.comp_add_right d) N h v
  have hk := part_integrable (show Integrable (fun y => f (y-d)) by
    simpa only [sub_eq_add_neg] using hf.comp_add_right (-d)) N h v
  rw [← density_shift N hh,← density_diff N hh]
  unfold density
  have hl : Integrable (fun x => 2 * part N h v f x - part N h v (fun y => f (y+d)) x) := hi.sub hj
  rw [he,integral_div,integral_sub hl hk,integral_sub hi hj,integral_const_mul]
  unfold d
  ring

end SeedCore.V5.B8PhysicalGreen

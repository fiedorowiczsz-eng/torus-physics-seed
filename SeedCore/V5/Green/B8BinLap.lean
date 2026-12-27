import SeedCore.V5.Green.B8BinShift

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open B8Green (centre centre_neutral centre_eq)
variable {h : ℝ} {f : X → ℝ}

/-- The finite-volume projection intertwines the real-space stencil
and the actual periodic SEED operator, including at the seam. -/
theorem density_lap (hf : Integrable f) (N : ℕ) (hh : 0 < h) (v : Grid (N+1)) :
    density N h (diffOp h f) v =
    lap (n := cube (N+1)) (density N h f) v / h^2 := by
  have he : part N h v (diffOp h f) =
      fun x => ∑ i, part N h v (fun y => term h f y i) x := by
    funext x
    by_cases hz : v = bin N h x <;> simp [part,diffOp,hz]
  rw [density,he,integral_finsetSum _ (fun i _ => part_integrable (term_int hf h i) _ _ _),
    Finset.sum_div,lap,divergence,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← density,density_term hf N hh]
  simp only [diff,electro,after_eq,before_eq,sub_add_cancel]
  ring

theorem inverted (hf : Integrable f) (N : ℕ) (hh : 0 < h) :
    lapGreen (n := cube (N+1)) (centre (density N h (diffOp h f))) =
      fun v => centre (n := cube (N+1)) (density N h f) v / h^2 := by
  have hn : ∑ v, density N h (diffOp h f) v = 0 := by
    simp_rw [density_lap hf N hh]
    rw [← Finset.sum_div,lap_sum_zero,zero_div]
  rw [centre_eq _ hn]
  symm
  apply lapGreen_unique
  · rw [← Finset.sum_div,centre_neutral,zero_div]
  · funext v
    rw [density_lap hf N hh,lap,lap,divergence,divergence,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold diff electro centre
    ring

theorem exact_recovery (hf : Integrable f) (N : ℕ) (hh : 0 < h) (z : Site) :
    solve N h (diffOp h f) z =
    centre (n := cube (N+1)) (density N h f) (wrap (N+1) z) := by
  rw [solve,inverted hf N hh,mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne')]

/-- A point source of spread h and its uniform compensator act on
every integrable test exactly, at each mesh size. -/
theorem exact_weak (hf : Integrable f) (N : ℕ) (hh : 0 < h) :
    (∫ x, cell N h x * diffOp h f (0-x)) =
    centre (n := cube (N+1)) (density N h f) 0 := by
  have he := (one_grid N hh (diff_int hf h) 0).symm.trans (exact_recovery hf N hh 0)
  rw [wrap_zero,show position h 0 = 0 by ext i; simp [position],potential] at he
  exact he

end SeedCore.V5.B8PhysicalGreen

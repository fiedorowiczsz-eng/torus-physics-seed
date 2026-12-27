import SeedCore.V5.Green.B8InversionCriterion

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



namespace Tests
open InnerProductSpace Laplacian

theorem finite_volume : Inverts Example.N Example.h :=
  (inversion_iff (Example.refines.mesh.eventually self_mem_nhdsWithin)).mpr Example.refines

def fixedWidth (j : ℕ) := 1 / (((j+1:ℕ):ℝ))

theorem fixed_width_fails :
    Tendsto fixedWidth atTop (𝓝[>] 0) ∧ ¬ Inverts id fixedWidth := by
  have hp : ∀ᶠ j in atTop, 0 < fixedWidth j :=
    Eventually.of_forall fun j => by unfold fixedWidth; positivity
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩,?_⟩
  · exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  · intro hi
    obtain ⟨j,hj⟩ := ((width_forced hp hi).eventually (eventually_ge_atTop 2)).exists
    have hu : 0 < (((j+1:ℕ):ℝ)) := by positivity
    change 2 ≤ (((j+1:ℕ):ℝ)) * (1 / (((j+1:ℕ):ℝ))) at hj
    rw [mul_one_div_cancel hu.ne'] at hj
    norm_num at hj

theorem fixed_step_fails : ¬ Inverts id (fun _ => 1) := by
  intro hi
  have h := mesh_forced (Eventually.of_forall fun _ => one_pos) hi
  have he : (1:ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (h.mono_right nhdsWithin_le_nhds)
  norm_num at he

theorem invertible_iff (N : ℕ → ℕ) (h : ℕ → ℝ) (hp : ∀ j, 0 < h j) :
    Inverts N h ↔ Tendsto h atTop (𝓝[>] 0) ∧
      Tendsto (fun j => (((N j+1:ℕ):ℝ)*h j)) atTop atTop := by
  rw [inversion_iff (Eventually.of_forall hp)]
  exact ⟨fun H => ⟨H.mesh,H.sides⟩,fun H => ⟨H.1,H.2⟩⟩

end Tests

end SeedCore.V5.B8PhysicalGreen

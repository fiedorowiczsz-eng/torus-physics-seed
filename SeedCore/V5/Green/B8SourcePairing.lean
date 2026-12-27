import SeedCore.V5.Green.B8TileLimit
import SeedCore.V5.Green.B8BinLap

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real




section
variable {N : ℕ → ℕ} {h : ℕ → ℝ} {f : X → ℝ}

/-- The shrinking, neutralized discrete source in the duality pairing. -/
theorem source_pairing (H : Refinement N h) (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun j => ∫ x, cell (N j) (h j) x * diffOp (h j) f (0-x)) atTop (𝓝 (f 0)) := by
  apply (source_limit H hf hs).congr'
  filter_upwards [H.mesh.eventually self_mem_nhdsWithin] with j hj
  exact (exact_weak (hf.integrable_of_hasCompactSupport hs) (N j) (mem_Ioi.mp hj)).symm

end

/- An explicit family suffices when proving the continuum identity.
All comparisons in the limit theorems themselves use arbitrary refinements. -/
namespace Example
def N (j : ℕ) := (j+1)^2
def h (j : ℕ) := 1 / ((j+1:ℕ):ℝ)

theorem refines : Refinement N h := by
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => ?_⟩
    · exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    · rw [mem_Ioi]; unfold h; positivity
  · have ht : Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    refine tendsto_atTop_mono (fun j => ?_) ht
    have hh : (0 : ℝ) < ((j+1:ℕ):ℝ) := by positivity
    unfold h N
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hh,Nat.cast_add (m := (j+1)^2),
      Nat.cast_one,Nat.cast_pow]
    nlinarith

end Example

end SeedCore.V5.B8PhysicalGreen

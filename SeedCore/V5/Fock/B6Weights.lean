import SeedCore.V5.Hydrogen.B6SpinGroup
import SeedCore.V5.Hydrogen.B6CoverLie
import SeedCore.L0_SU2Characterization
import SeedAlternatives

/-!
The large-spin behavior is already visible at the first matrix coefficient.
We use the same normalized symmetric powers, as in the shell representation.
-/
set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SU2Characterization
open SeedCore.L5_HydrogenLevels Matrix
open SeedCore.V5.B6Cover Filter Topology
open scoped Kronecker

namespace SeedCore.V5.B6Weights

def clock (t : ℝ) : SU2 :=
  ⟨U (rot t) 0, by
    obtain ⟨h₁,h₂,h₃⟩ := matrix_ok (a := rot t) (c := 0)
      (by rw [SeedAlternatives.clock_unit,zero_mul,add_zero])
    exact mem_specialUnitaryGroup_iff.mpr ⟨⟨h₁,h₂⟩,h₃⟩⟩

theorem clock_zero : clock 0 = 1 := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [clock,U,rot]

theorem clock_continuous : Continuous clock := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U,rot] <;> fun_prop

def rotation (t : ℝ) := cover (clock t,1)

theorem rotation_zero : rotation 0 = 1 := by
  rw [rotation,clock_zero]
  exact map_one cover

theorem rotation_small : Tendsto (fun k : ℕ => rotation (Real.pi / k)) atTop (𝓝 1) := by
  have hc : Continuous rotation := continuous_cover.comp
    (clock_continuous.prodMk continuous_const)
  have ht : Tendsto (fun k : ℕ => Real.pi / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← rotation_zero]
  exact hc.continuousAt.tendsto.comp ht

theorem highest (k : ℕ) :
    B6Spin.coherent k (Pi.single 0 1) = Pi.single 0 1 := by
  funext r
  by_cases hr : r = 0
  · subst r
    simp [B6Spin.coherent,B6Spin.binomNorm]
  · have hn : r.val ≠ 0 := by intro h; exact hr (Fin.ext h)
    simp [B6Spin.coherent,hn,Pi.single_eq_of_ne hr]

theorem first_entry (k : ℕ) (g : SU2) :
    (B6Spin.spinRep k g).val 0 0 = g.val 0 0 ^ k := by
  have h := B6Spin.symPower_coherent k g.val (Pi.single 0 1)
  rw [highest,mulVec_single_one,mulVec_single_one] at h
  rw [B6Spin.spinRep_val]
  have hi := congrFun h 0
  simpa [B6Spin.coherent,B6Spin.binomNorm] using hi

theorem first_pair (k : ℕ) (t : ℝ) :
    (B6Spin.pairRep k (clock t,1)).val (0,0) (0,0) = rot (k * t) := by
  rw [B6Spin.pairRep_val,kronecker_apply,first_entry,first_entry]
  simp [clock,U,SeedAlternatives.rot_power]

theorem first_sign (k : ℕ) (hk : k ≠ 0) :
    (B6Spin.pairRep k (clock (Real.pi/k),1)).val (0,0) (0,0) = -1 := by
  rw [first_pair,mul_div_cancel₀ _ (by exact_mod_cast hk)]
  simp [rot]

end SeedCore.V5.B6Weights

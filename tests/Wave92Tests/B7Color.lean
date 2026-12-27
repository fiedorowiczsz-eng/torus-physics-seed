import SeedCore.V5.Zeeman.B7Color

/-! Two directions of perturbation at the same simple level. -/
set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix
open Filter
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_CurvedJRAndLandauG2
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_SpinorLLLAndChiralHF
open SeedCore.L0_SU2Characterization (U matrix_ok)
open Real (sin cos)
namespace SeedCore.V5.B7TripletTests
open SeedCore.V5.B7Triplet
open SeedCore.V5.B7Field (FieldBranch)
open SeedCore.V5.B7Reversal (family)


theorem strictly_positive : 0 < mass (1/2) := by
  have hh : 1 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold mass cos0
  linarith

theorem distinct_response (d : LinkArray cell) :
    ∃ e f v w, FieldBranch ω (op (1/2)) 0 1 bell e v ∧
      FieldBranch ω (family (mass (1/2)) (1/2) 0 (links 0) 0 d) 0 1 bell f w ∧
      deriv e 0 - deriv f 0 = 1/2 := by
  obtain ⟨e,v,h,h',_⟩ := color_branch (1/2)
  obtain ⟨f,w,g,_,g',_⟩ := scalar_branch (1/2) d
  exact ⟨e,f,v,w,h,g,by rw [h'.deriv,g'.deriv,sub_zero]⟩

theorem no_wilson : ∃ e v, FieldBranch ω (op 0) 0 1 bell e v ∧
    HasDerivAt e 0 0 ∧ HasDerivAt (fun t => op 0 t bell) 0 0 := by
  obtain ⟨e,v,h,h',_⟩ := color_branch 0
  exact ⟨e,v,h,h',by simpa only [zero_smul] using slope 0 bell⟩

end SeedCore.V5.B7TripletTests

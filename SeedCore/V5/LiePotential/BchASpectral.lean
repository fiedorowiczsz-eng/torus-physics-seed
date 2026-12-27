import SeedCore.V5.LiePotential.BchAExp
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Postać osiowa dowolnego pojedynczego łącza SU(2)

Wektor własny nad ℂ po unormowaniu daje pierwszą kolumnę ramy Hopfa.
Unitarność i wyznacznik jeden narzucają drugą kolumnę.
Nie narzucamy wspólnej osi na różnych łączach.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

theorem first_column (U : Mat2) :
    ∃ (u : SeedPair) (z : ℂ), normSq u = 1 ∧ ∀ i, (U * frame u) i 0 = z * frame u i 0 := by
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue U.mulVecLin
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have he : U *ᵥ v = z • v := hv.apply_eq_smul
  let d := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
  have hp : 0 < d := by
    by_cases h : v 0 = 0
    · have h' : v 1 ≠ 0 := by
        intro h₁
        exact hv.2 (by funext i; fin_cases i <;> simp [h,h₁])
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h'))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
  let c : ℂ := ((Real.sqrt d)⁻¹ : ℝ)
  let u : SeedPair := (c * v 0, c * v 1)
  have hc : ‖c‖ ^ 2 = d⁻¹ := by
    unfold c
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hp.le]
  have hu : normSq u = 1 := by
    simp only [u, normSq, norm_mul, mul_pow, hc, ← mul_add]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨u,z,hu,fun i => ?_⟩
  have col (j : Fin 2) : frame u j 0 = c * v j := by fin_cases j <;> rfl
  have hi := congrFun he i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
  simp only [Matrix.mul_apply, Fin.sum_univ_two, col]
  linear_combination c * hi

theorem su2_hopf {U : Mat2} (hu : IsSU2Mat U) :
    ∃ u, normSq u = 1 ∧ ∃ t, U = hopfRot t u := by
  obtain ⟨u,z,h,hcol⟩ := first_column U
  have hf := frame_su2 h
  let W := (frame u)ᴴ * U * frame u
  have hw : IsSU2Mat W := su2_mul (su2_mul (su2_dagger hf) hu) hf
  have h10 : W 1 0 = 0 := by
    calc W 1 0 = z * ((frame u)ᴴ * frame u) 1 0 := by
           rw [show W = (frame u)ᴴ * (U * frame u) from Matrix.mul_assoc _ _ _,
             Matrix.mul_apply, Matrix.mul_apply]
           simp only [Fin.sum_univ_two, hcol]
           ring
         _ = 0 := by rw [hf.1]; simp
  have hadj : Wᴴ = W.adjugate :=
    SeedCore.V5.B6Cover.su2_adjugate ⟨W,(su2_iff W).mpr hw⟩
  rw [Matrix.adjugate_fin_two] at hadj
  have h01 : W 0 1 = 0 := by
    have e := congrFun (congrFun hadj 0) 1
    change star (W 1 0) = -W 0 1 at e
    simpa [h10] using e.symm
  have hd := diagonal_stabilizer hw (by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [diag₂, Matrix.mul_apply, Fin.sum_univ_two, h10, h01])
  refine ⟨u,h,(W 0 0).arg,?_⟩
  rw [hopf_conjugate h, ← hd]
  unfold W
  simp only [Matrix.mul_assoc, hf.2.1, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hf.2.1, Matrix.one_mul]

theorem noncentral_hopf {U : Mat2} (hu : IsSU2Mat U) (hp : U ≠ 1) (hm : U ≠ -1) :
    ∃ u, normSq u = 1 ∧ ∃ t, Real.sin t ≠ 0 ∧ U = hopfRot t u := by
  obtain ⟨u,h,t,rfl⟩ := su2_hopf hu
  refine ⟨u,h,t,?_,rfl⟩
  intro hs
  have he : Real.cos t ^ 2 = 1 := by simpa [hs] using Real.sin_sq_add_cos_sq t
  rcases sq_eq_one_iff.mp he with hc | hc
  · exact hp (by simp [hopfRot, hs, hc])
  · exact hm (by simp [hopfRot, hs, hc])

end SeedCore.V5.BchA

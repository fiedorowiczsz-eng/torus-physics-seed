import SeedCore.V5.Sector.LockUAction
import SeedCore.V5.YangMills.B1RestrictColour

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.Product
namespace SeedCore.V5.LockU

/-! The shared colour fixed space.  No physical link hypothesis is
needed for centrality.  A physical central link has one of two signs,
which the reflections alone cannot distinguish. -/

open SeedCore.V5.B1Restrict (axis inFrame_diagonal axis_self)

theorem zero_of_neg_fixed {V : Type} [AddCommGroup V] [Module ℝ V]
    {v : V} (h : -v = v) : v = 0 := by
  apply smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • v = (2 : ℝ) • (0 : V)
  rw [two_smul, smul_zero]
  simpa only [h] using neg_add_cancel v

theorem diagonal_of_rotate_z {M : Mat2} (hz : rotate .z M = M) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  have h01 := congrFun (congrFun hz 0) 1
  have h10 := congrFun (congrFun hz 1) 0
  simp only [rotate, herm, sigma, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  simp [Tilt.axisZ] at h01 h10
  exact ⟨zero_of_neg_fixed h01, zero_of_neg_fixed h10⟩

theorem central_of_rotated {M : Mat2} (h : ∀ k, rotate k M = M) :
    M = M 0 0 • (1 : Mat2) := by
  obtain ⟨h01, h10⟩ := diagonal_of_rotate_z (h .z)
  have h11 := congrFun (congrFun (h .x) 0) 0
  simp only [rotate, herm, sigma, Matrix.mul_apply, Fin.sum_univ_two] at h11
  simp [Tilt.axisX] at h11
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

theorem central_sign {M : Mat2} (h : M = M 0 0 • (1 : Mat2)) (hM : IsSU2Mat M) :
    M = 1 ∨ M = -1 := by
  have hd := hM.2.2
  rw [h] at hd
  have hs : M 0 0 ^ 2 = 1 := by simpa [Matrix.det_fin_two, sq] using hd
  rcases sq_eq_one_iff.mp hs with hp | hm
  · exact Or.inl (h.trans (by rw [hp, one_smul]))
  · exact Or.inr (h.trans (by rw [hm, neg_one_smul]))

def coord (K : Color) : ℝ := axis pole K.val

theorem coord_pole : coord (fromSeed pole) = 1 := axis_self pole_unit

theorem coord_radial (u : ℝ) : coord (u • fromSeed pole) = u := by
  change trPair (u • (fromSeed pole).val) (fromSeed pole).val = u
  rw [trPair_smul_left, show trPair (fromSeed pole).val (fromSeed pole).val = 1 from coord_pole,
    mul_one]

theorem coord_entries (K : Color) :
    K.val 0 0 = (coord K : ℂ) ∧ K.val 1 1 = -(coord K : ℂ) := by
  simpa only [coord, inFrame, frame_pole, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    inFrame_diagonal pole_unit (K := K.val) K.property

/-- Twice the projection onto the pole, also useful for arbitrary current tests. -/
theorem rotate_z_sum (K : Color) :
    K + rotateC .z K = (2 * coord K) • fromSeed pole := by
  obtain ⟨h0,h1⟩ := coord_entries K
  apply Subtype.ext
  rw [Submodule.coe_add, rotateC_val, rotate, herm, Submodule.coe_smul, ← Complex.coe_smul,
    ← Tilt.axisZ_seed]
  ext i j : 2
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [sigma, Tilt.axisZ, h0, h1] <;> ring

theorem radial_of_rotate_z {K : Color} (h : rotateC .z K = K) :
    K = coord K • fromSeed pole := by
  apply smul_right_injective Color (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • K = (2 : ℝ) • coord K • fromSeed pole
  rw [two_smul, smul_smul]
  simpa only [h] using rotate_z_sum K

theorem parity_x_color (K : Color) : parity .x • K = -K := by
  apply Subtype.ext
  rw [Submodule.coe_smul, Submodule.coe_neg]
  simp only [parity, neg_one_smul]

theorem zero_of_rotateC {K : Color} (h : ∀ k, rotateC k K = K) : K = 0 := by
  have hK := radial_of_rotate_z (h .z)
  have hx := h .x
  rw [hK, map_smul, rotate_pole, parity_x_color, smul_neg] at hx
  exact hK.trans (zero_of_neg_fixed hx)

theorem transverse_neg {K : Color} (h : coord K = 0) : rotateC .z K = -K := by
  have hs := rotate_z_sum K
  rw [h, mul_zero, zero_smul] at hs
  exact eq_neg_of_add_eq_zero_right hs

end SeedCore.V5.LockU

import SeedCore.V5.LiePotential.BchAPauli
import SeedCore.V5.LiePotential.BchAEdges

/-!
# Trzy prostopadłe logarytmy

Na dwóch drogach wybieramy kolejno (iZ, iY) i (W,W), gdzie
W = exp(iπX/4) i Z,Y,X są macierzami Pauliego. Oba iloczyny to
iX. Dzięki prostopadłości znamy dokładny minimalny koszt rotacji,
a także odległość kolejnego możliwego kosztu od minimum.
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

namespace Orthogonal

open Mirror (X Y X_spec Y_spec)

open SeedCore.L5_JRCurrent (turn turn_hopf)

def U : Mat2 := hopfRot (Real.pi/2) north
def V : Mat2 := hopfRot (Real.pi/2) Y
def W : Mat2 := hopfRot (Real.pi/4) X

theorem U_su2 : IsSU2Mat U := hopf_su2 north_unit _
theorem W_su2 : IsSU2Mat W := hopf_su2 X_spec.1 _

theorem Z_spec : blochHiggs north = Mirror.pauli 0 0 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;> norm_num [blochHiggs_explicit,north,Mirror.pauli]

theorem square_W : W * W = hopfRot (Real.pi/2) X := by
  rw [W,hopf_add X_spec.1,show Real.pi/4 + Real.pi/4 = Real.pi/2 by ring]

theorem products : U * V = W * W := by
  rw [square_W,U,V,← turn_hopf north_unit,← turn_hopf Y_spec.1,← turn_hopf X_spec.1]
  simp only [turn,Real.sin_pi_div_two,Real.cos_pi_div_two,Complex.ofReal_one,Complex.ofReal_zero,
    zero_smul,one_mul,zero_add,Z_spec,Y_spec.2,X_spec.2]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Mirror.pauli,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]

theorem V_edge : Uᴴ * (W * W) = V := by
  rw [← products,cancel_dagger (adjoint_unitary U_su2)]

def quarter (u : SeedPair) : Color := (Real.pi/2) • fromSeed u
def eighth : Color := (Real.pi/4) • fromSeed X
def baseCurl : Color := quarter north + quarter Y - quarter X

theorem quarter_link {u : SeedPair} (hu : normSq u = 1) :
    link 1 (quarter u) = hopfRot (Real.pi/2) u := by rw [quarter,link_axis hu,one_mul]

theorem eighth_link : link 1 eighth = W := by rw [eighth,link_axis X_spec.1,one_mul,W]

theorem eighth_double : eighth + eighth = quarter X := by
  rw [eighth,← add_smul,show Real.pi/4 + Real.pi/4 = Real.pi/2 by ring]
  rfl

theorem pythagoras (z y x : ℝ) :
    lengthSq (z • fromSeed north + y • fromSeed Y - x • fromSeed X) = z^2 + y^2 + x^2 := by
  have he : (z • fromSeed north + y • fromSeed Y - x • fromSeed X).val = Mirror.pauli (-x) y z := by
    ext i j : 2
    simp only [Submodule.coe_sub,Submodule.coe_add,Submodule.coe_smul,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,fromSeed,Z_spec,Y_spec.2,X_spec.2]
    fin_cases i <;> fin_cases j <;> norm_num [Mirror.pauli] <;> ring
  rw [lengthSq,he,Mirror.length_coordinates]
  ring

theorem base_length : lengthSq baseCurl = 3*Real.pi^2/4 := by
  rw [baseCurl,quarter,quarter,quarter,pythagoras]
  ring

theorem quarter_log {u : SeedPair} (hu : normSq u = 1) {A : Color}
    (h : link 1 A = hopfRot (Real.pi/2) u) :
    ∃ t : ℝ, A = t • fromSeed u ∧ Real.pi^2/4 ≤ t^2 ∧
      (t = Real.pi/2 ∨ 9*Real.pi^2/4 ≤ t^2) := by
  let t := SeedCore.V5.B1Restrict.axis u A.val
  have ht : A = t • fromSeed u := logarithm_on_axis hu (by simp) h
  rw [ht,link_axis hu,one_mul] at h
  obtain ⟨k,hk⟩ := (hopf_eq_iff_mod hu _ _).mp h
  refine ⟨t,ht,?_⟩
  rcases lt_trichotomy k 0 with hn | hz | hp
  · have he : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have ht' : 3 * Real.pi / 2 ≤ -t := by
      linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]
    have hs := pow_le_pow_left₀ (by positivity) ht' 2
    exact ⟨by linarith [sq_nonneg Real.pi],Or.inr (by linarith)⟩
  · rw [hz,Int.cast_zero,mul_zero] at hk
    have he := sub_eq_zero.mp hk
    exact ⟨by rw [he]; linarith,Or.inl he⟩
  · have he : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have ht' : 3 * Real.pi / 2 ≤ t := by
      linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le,Real.pi_pos]
    have hs := pow_le_pow_left₀ (by positivity) ht' 2
    exact ⟨by linarith [sq_nonneg Real.pi],Or.inr (by linarith)⟩

end Orthogonal

end SeedCore.V5.BchA

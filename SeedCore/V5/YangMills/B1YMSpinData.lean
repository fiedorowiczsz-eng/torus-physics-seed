import SeedCore.V5.YangMills.B1YMColor

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Jawny dublet o gęstości izospinu proporcjonalnej do macierzy
jednostkowej oraz jednocześnie niezerowym prądzie i źródle chiralnym. -/

namespace Balanced

/-- Dwa ortogonalne kolory o równej gęstości. Mają przeciwne polaryzacje
spinowe i przeciwne względne fazy prawej składowej. -/
def spin : IsoSpinor := fun i =>
  if i = 0 then ((2,0),(Complex.I,0)) else ((0,2),(0,-Complex.I))

def axis : Color := fromSeed pole

theorem axis_matrix : axis.val = !![1,0;0,-1] := by
  change blochHiggs pole = _
  rw [blochHiggs_explicit]
  simp [pole]

theorem axis_sq : axis.val * axis.val = 1 := by
  change blochHiggs pole * blochHiggs pole = _
  rw [blochHiggs_sq,pole_unit]
  simp

theorem iso_trace (M : Mat2) :
    jrInner spin (isoActSpinor M spin) = 5 * Matrix.trace M := by
  norm_num [jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
    spin, Matrix.trace_fin_two]
  rw [Complex.conj_ofNat]
  linear_combination -(M 0 0 + M 1 1) * Complex.I_sq

theorem axial_value :
    (jrInner spin (isoActSpinor axis.val (onSpin axial spin))).re = 8 := by
  rw [axis_matrix]
  norm_num [jrInner, Fin.sum_univ_two, diracInner, pairInner, actSpinor_apply,
    spin, onSpin, axial, Complex.mul_re, Complex.mul_im]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem link_value (r : ℝ) (x : Sites n) :
    jrCurrent axis.val r (fun _ _ => 1) (fun _ => spin) 2 x = 6 := by
  rw [jrCurrent_eval, Matrix.mul_one, axis_matrix]
  norm_num [jrBond, jrInner, Fin.sum_univ_two, diracInner, pairInner, spin,
    actSpinor_apply, onSpin, hop, pauli, linearStep, Complex.mul_re, Complex.mul_im]
  ring

end Balanced

end SeedCore.V5.B1YM

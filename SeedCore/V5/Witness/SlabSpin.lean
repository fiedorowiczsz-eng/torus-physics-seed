import SeedCore.V5.Unification.UniFlavour
import SeedCore.V5.Unification.UniLocal
import SeedCore.V5.Witness.LightUGrid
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
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

/-! A massive, Wilson-coupled sector with exactly two fundamental flavours.
The pair (a,b) records the left and right amplitudes of spin up. The spin
down colour exchanges the two Weyl factors. Opposite charge is implemented
by a second doublet whose two Weyl factors have also been exchanged. -/

def plus (v : SeedPair) : DiracSpinor := ((v.1,0),(v.2,0))

def minus (v : SeedPair) : DiracSpinor := ((0,v.2),(0,v.1))

def rev (v : SeedPair) : SeedPair := (v.2,v.1)

def both (v : SeedPair) := mix pole (plus v) (minus v)

theorem both_eval (v : SeedPair) : both v = ![plus v, minus v] := by
  rw [both,mix_as_iso,frame_pole,actSpinor_one]

theorem rev_rev (v : SeedPair) : rev (rev v) = v := rfl

theorem scalar_density (v : SeedPair) :
    jrDensity (both v) = 2 * diracDensity (plus v) ∧
    diracDensity (plus (rev v)) = diracDensity (plus v) := by
  simp only [both_eval,jrDensity,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    diracDensity,plus,minus,rev,normSq]
  constructor <;> ring

theorem no_colour_density (v : SeedPair) : charge (both v) = 0 := by
  apply color_ext
  intro K
  have ht : K.val 0 0 + K.val 1 1 = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using traceless K
  have he : jrInner (both v) (isoActSpinor K.val (both v)) =
      (K.val 0 0 + K.val 1 1) * (star v.1 * v.1 + star v.2 * v.2) := by
    simp [both_eval,jrInner,isoActSpinor,isoActPair,diracInner,pairInner,Fin.sum_univ_two,
      plus,minus]
    ring
  rw [charge_pair,he,ht]
  simp [trPair]

theorem mixed_same (r : ℝ) (a : Fin 3) (v w : SeedPair) :
    mixedCoeff r a (minus v) (minus w) = mixedCoeff r a (plus v) (plus w) := by
  fin_cases a <;> simp [mixedCoeff,diracInner,pairInner,hop,plus,minus,pauli,linearStep] <;> ring

theorem mixed_cross (r : ℝ) (a : Fin 3) (v w : SeedPair) :
    mixedCoeff r a (plus (rev v)) (minus (rev w)) = -mixedCoeff r a (plus v) (minus w) ∧
    mixedCoeff r a (minus (rev v)) (plus (rev w)) = -mixedCoeff r a (minus v) (plus w) := by
  fin_cases a <;> simp [mixedCoeff,diracInner,pairInner,hop,plus,minus,rev,pauli,linearStep]

theorem mixed_axial (r : ℝ) (v w : SeedPair) :
    mixedCoeff r 2 (plus v) (minus w) = 0 ∧ mixedCoeff r 2 (minus v) (plus w) = 0 := by
  simp [mixedCoeff,diracInner,pairInner,hop,plus,minus,pauli,linearStep]

theorem mixed_transverse (r : ℝ) {a : Fin 3} (ha : a ≠ 2) (v w : SeedPair) :
    mixedCoeff r a (plus (rev v)) (plus (rev w)) = mixedCoeff r a (plus v) (plus w) := by
  fin_cases a
  · simp [mixedCoeff,diracInner,pairInner,hop,plus,rev,pauli,linearStep]
    ring
  · simp [mixedCoeff,diracInner,pairInner,hop,plus,rev,pauli,linearStep]
    ring
  · exact (ha rfl).elim

theorem colour_bond (r : ℝ) (a : Fin 3) (K : Color) (z : ℂ) (v w : SeedPair) :
    jrBond r a (K.val * (z • (1 : Mat2))) (both v) (both w) =
      z * (K.val 0 1 * mixedCoeff r a (plus v) (minus w) +
           K.val 1 0 * mixedCoeff r a (minus v) (plus w)) := by
  have ht : K.val 1 1 = - K.val 0 0 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,add_comm] using traceless K
  rw [both,both,jrBond_all,mixed_same]
  simp only [inFrame,frame_pole,conjTranspose_one,one_mul,Matrix.mul_smul,mul_one,
    Matrix.smul_apply, smul_eq_mul,ht]
  ring

theorem neutral_bond (r : ℝ) (a : Fin 3) (z : ℂ) (v w : SeedPair) :
    jrBond r a (z • (1 : Mat2)) (both v) (both w) =
      2 * (z * mixedCoeff r a (plus v) (plus w)) := by
  rw [both,both,jrBond_all,mixed_same]
  simp [inFrame,frame_pole]
  ring

theorem flavour_cancellation (r : ℝ) (a : Fin 3) (K : Color) (z z' : ℂ)
    (hz : a ≠ 2 → z = z') (v w : SeedPair) :
    jrBond r a (K.val * (z • (1 : Mat2))) (both v) (both w) +
    jrBond r a (K.val * (z' • (1 : Mat2))) (both (rev v)) (both (rev w)) = 0 := by
  rw [colour_bond,colour_bond,(mixed_cross r a v w).1,(mixed_cross r a v w).2]
  by_cases h : a = 2
  · rw [h,(mixed_axial r v w).1,(mixed_axial r v w).2]
    ring
  · rw [hz h]
    ring

end SeedCore.V5.Slab

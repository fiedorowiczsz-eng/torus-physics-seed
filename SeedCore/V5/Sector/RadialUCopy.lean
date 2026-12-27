import SeedCore.V5.Sector.RadialUData

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! A colour copy is an injection, not a sum over colours. When a matrix
acts between two copies with the same support, only one diagonal entry
survives. This applies also to the Wilson piece of a bond. -/

variable {n : Fin 3 → ℕ}

def copySpin (j : Fin 2) (p : DiracSpinor) : IsoSpinor :=
  fun k => if k = j then p else 0

def copyField (j : Fin 2) (P : DiracField n) : DoubletField n :=
  fun x => copySpin j (P x)

theorem lockSpin_P (P D : DiracField n) (j : Fin 2) :
    lockSpin P D (0,j) = copyField j P := rfl

theorem lockSpin_D (P D : DiracField n) (j : Fin 2) :
    lockSpin P D (1,j) = copyField j D := rfl

theorem copySpin_here (j : Fin 2) (p : DiracSpinor) : copySpin j p j = p := by simp [copySpin]

theorem copySpin_add (j : Fin 2) (p d : DiracSpinor) :
    copySpin j (p + d) = copySpin j p + copySpin j d := by
  funext k
  by_cases h : k = j <;> simp [copySpin, h]

theorem copySpin_smul (j : Fin 2) (z : ℂ) (p : DiracSpinor) :
    copySpin j (z • p) = z • copySpin j p := by
  funext k
  by_cases h : k = j <;> simp [copySpin, h]

theorem copySpin_deriv_iff (j : Fin 2) (p : ℝ → DiracSpinor)
    (v : DiracSpinor) (t : ℝ) :
    HasDerivAt (fun s => copySpin j (p s)) (copySpin j v) t ↔ HasDerivAt p v t := by
  rw [hasDerivAt_pi]
  constructor
  · intro h
    simpa only [copySpin_here] using h j
  · intro h k
    by_cases hk : k = j
    · subst k
      simpa only [copySpin_here] using h
    · simp only [copySpin, ite_eq_right hk]
      exact hasDerivAt_const _ _

theorem copySpin_onSpin {F : DiracSpinor → DiracSpinor} (hF : SpinLinear F)
    (j : Fin 2) (p : DiracSpinor) :
    onSpin F (copySpin j p) = copySpin j (F p) := by
  have hz : F 0 = 0 := by simpa only [zero_smul, add_zero] using hF 0 0 p p
  funext k
  by_cases h : k = j <;> simp [onSpin, copySpin, h, hz]

theorem massOp_linear (b : Mode) : SpinLinear (massOp b) := by
  cases b
  · exact axial_linear
  · exact betaSpin_linear

theorem copySpin_act (M : Mat2) (j k : Fin 2) (p : DiracSpinor) :
    isoActSpinor M (copySpin j p) k = M k j • p := by
  fin_cases j <;> simp [actSpinor_apply, copySpin]

theorem copySpin_inner (j : Fin 2) (p : DiracSpinor) (Y : IsoSpinor) :
    jrInner (copySpin j p) Y = diracInner p (Y j) := by
  fin_cases j <;> simp [jrInner, Fin.sum_univ_two, copySpin, diracInner, pairInner]

theorem copySpin_matrix (M : Mat2) (j : Fin 2) (p d : DiracSpinor) :
    jrInner (copySpin j p) (isoActSpinor M (copySpin j d)) =
      M j j * diracInner p d := by
  rw [copySpin_inner, copySpin_act]
  simp only [diracInner, Prod.smul_fst, Prod.smul_snd, pairInner_smul_right, mul_add]

theorem copySpin_density (j : Fin 2) (p : DiracSpinor) :
    jrDensity (copySpin j p) = diracDensity p := by
  apply Complex.ofReal_injective
  rw [← jrInner_self, copySpin_inner, copySpin_here, diracInner_self]

/-- Unit normalization in the real trace metric used by the Higgs equation. -/
theorem pole_sq : (fromSeed pole).val * (fromSeed pole).val = 1 := by
  change blochHiggs pole * blochHiggs pole = 1
  rw [blochHiggs_sq, pole_unit]
  simp

theorem pole_pair : trPair (fromSeed pole).val (fromSeed pole).val = 1 := by
  rw [trPair, pole_sq]
  norm_num [Matrix.trace_fin_two]

theorem pole_diag : (fromSeed pole).val = !![1, 0; 0, -1] := by
  change blochHiggs pole = _
  rw [blochHiggs_explicit]
  simp [pole]

theorem pole_copy (j : Fin 2) (p : DiracSpinor) :
    isoActSpinor (fromSeed pole).val (copySpin j p) =
      (pol j : ℂ) • copySpin j p := by
  funext k
  rw [copySpin_act, pole_diag]
  fin_cases j <;> fin_cases k <;> simp [copySpin, pol]

/-- Diagonal entry of any Hermitian traceless probe in the pole frame. -/
theorem colour_diag (K : Color) (j : Fin 2) :
    K.val j j = ((pol j * trPair (fromSeed pole).val K.val : ℝ) : ℂ) := by
  have ht := traceless K
  rw [Matrix.trace_fin_two] at ht
  have h₁ : K.val 1 1 = - K.val 0 0 := eq_neg_of_add_eq_zero_right ht
  have hr : ((K.val 0 0).re : ℂ) = K.val 0 0 := by
    have hu := congrArg (fun M : Mat2 => (M 0 0).im) (herm K)
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at hu
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      linarith
  have hp : trPair (fromSeed pole).val K.val = (K.val 0 0).re := by
    rw [trPair, pole_diag, Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, h₁]
  rw [hp, Complex.ofReal_mul, hr]
  fin_cases j <;> simp [pol, h₁]

theorem pol_square (j : Fin 2) : pol j * pol j = 1 := by
  fin_cases j <;> simp [pol]

end SeedCore.V5.RadialU

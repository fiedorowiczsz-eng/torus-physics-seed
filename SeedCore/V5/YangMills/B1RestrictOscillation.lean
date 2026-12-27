import SeedCore.V5.YangMills.B1RestrictMixed

/-!
# Dwie jednorodne linie o przeciwnych spinach i zamienionych składowych

Cały ładunek i prąd osiowy znikają identycznie. Współczynnik mieszany
oraz radialna część źródła skalarnego mają wspólny czynnik c Im(z).
Obliczenia nie zależą od rozmiaru kraty ani od wybranego u.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


namespace Oscillation

def p (c : ℝ) (z : ℂ) : DiracSpinor := ((c,0),(z,0))
def d (c : ℝ) (z : ℂ) : DiracSpinor := ((0,z),(0,c))

theorem diagonal (r c : ℝ) (z : ℂ) (a : Fin 3) :
    mixedCoeff r a (p c z) (p c z) = mixedCoeff r a (d c z) (d c z) := by
  fin_cases a <;> simp [mixedCoeff,diracInner,pairInner,hop,pauli,linearStep,p,d] <;> ring

theorem off_diagonal (r c : ℝ) (z : ℂ) (a : Fin 3) :
    mixedCoeff r a (p c z) (d c z) - star (mixedCoeff r a (d c z) (p c z)) =
      (4 * (c : ℂ) * (z.im : ℂ)) * ![1,-Complex.I,0] a := by
  fin_cases a <;> apply Complex.ext <;>
    simp [mixedCoeff,diracInner,pairInner,hop,pauli,linearStep,p,d,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem axial_difference (c : ℝ) (z : ℂ) :
    (diracInner (d c z) (axial (d c z))).re - (diracInner (p c z) (axial (p c z))).re =
      -4 * (c * z.im) := by
  simp [p,d,axial,diracInner,pairInner,Complex.mul_re,Complex.mul_im]
  ring

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

def pair (u : SeedPair) (c : ℝ) (z : ℂ) : DoubletField n :=
  join u (fun _ => p c z) (fun _ => d c z)

theorem gauss (hu : normSq u = 1) (hq : q ≠ 0) (c : ℝ) (z : ℂ) :
    gaussLaw (n := n) q (axisSite u 0) (embed u q 0) (axisLinks u 0) (constantHiggs u) 0
      (pair u c z) := by
  rw [pair,gauss_components hu hq]
  simp [p,d,diracInner,pairInner,diracDensity,normSq,divergence,diff,add_comm]

theorem charge_current (hu : normSq u = 1) (r q c : ℝ) (z : ℂ) :
    jrChargeCurrent (n := n) u r q (embed u q 0) (pair u c z) = 0 := by
  rw [jrCharge_eq_axis hu]
  suffices hh : jrCurrent (n := n) (blochHiggs u) r (embed u q 0) (pair u c z) = 0 by
    rw [hh,smul_zero]
  funext a x
  rw [pair,jrCurrent_all_generators hu]
  simp [gridLink_zero,inFrame_higgs hu,diag₂,← mixedCoeff_same,diagonal]

theorem aligned_iff (hu : normSq u = 1) (r q c : ℝ) (z : ℂ) :
    currentAligned (n := n) u r (embed u q 0) (pair u c z) ↔ c * z.im = 0 := by
  rw [pair,currentAligned_iff hu]
  constructor
  · intro h
    have hh := off_diagonal r c z 0
    rw [h 0 0,sub_self] at hh
    have he := congrArg Complex.re hh
    simp [Complex.mul_re,Complex.mul_im] at he
    exact mul_eq_zero.mpr he
  · intro h a x
    apply sub_eq_zero.mp
    rw [off_diagonal,mul_assoc (4 : ℂ),← Complex.ofReal_mul,h,Complex.ofReal_zero,
      mul_zero,zero_mul]

theorem balanced_iff (hu : normSq u = 1) (lam g c : ℝ) (z : ℂ) :
    scalarBalanced (n := n) u lam 1 g (pair u c z) ↔ g * (c * z.im) = 0 := by
  rw [pair,scalarBalanced_iff hu]
  constructor
  · intro h
    have hh := (h 0).1
    rw [axial_difference] at hh
    linarith
  · intro h x
    refine ⟨?_,Or.inr ?_⟩
    · rw [axial_difference]
      linarith
    · simp [p,d,diracInner,pairInner,axial]

end Oscillation

end SeedCore.V5.B1Restrict

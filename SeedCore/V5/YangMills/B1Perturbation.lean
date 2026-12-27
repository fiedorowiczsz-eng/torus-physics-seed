import SeedCore.V5.YangMills.B1YMSystem
import SeedCore.V5.YangMills.B1Charged
import SeedCore.V5.YangMills.B1Windows

/-!
Arbitrary C¹,¹ increments to the magnetic energy. They alter only the
electric force. Global bounds will use compactness on the physical
group, never a global bound on a nonphysical extension.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.B1Change

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable {P : Links n → ℝ}

def vel (w : Fields n) : Mom n →L[ℝ] Links n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (tangent w)

theorem local_force {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃L[ℝ] (Y →L[ℝ] ℝ)) {V : Z → ℝ} (hV : C11 V)
    {r : X → Z} (hr : ContDiff ℝ 1 r)
    (D : X → Y →L[ℝ] Z) (hD : ∀ p : Y, ContDiff ℝ 1 (fun w => D w p)) :
    LocallyLipschitz (fun w => -e.symm ((fderiv ℝ V (r w)).comp (D w))) := by
  have hd : ContDiff ℝ 1 D := contDiff_clm_apply_iff.mpr hD
  have hh := smooth_pair_lip (compose_clm_smooth (X := Y) (Y := Z))
    (hV.2.comp hr.locallyLipschitz) hd.locallyLipschitz
  have hm : ContDiff ℝ 1 (fun f => -e.symm f) := e.symm.contDiff.neg
  exact hm.locallyLipschitz.comp hh

def delta (P : Links n → ℝ) (w : Fields n) : Mom n :=
  -(momentumDual (n := n)).symm ((fderiv ℝ P w.1).comp (vel w))

theorem delta_pair (P : Links n → ℝ) (w : Fields n) (p : Mom n) :
    metric (delta P w) p = -fderiv ℝ P w.1 (vel w p) := by
  change momentumDual (delta P w) p = _
  rw [delta,map_neg,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem delta_lip (hP : C11 P) : LocallyLipschitz (delta P) :=
  local_force (X := Fields n) (Y := Mom n) (Z := Links n) momentumDual hP
    (r := Prod.fst) contDiff_fst vel (fun p => (tangent_smooth p).fst)

variable [∀ a, NeZero (n a)]

def vector (c : Couplings) (P : Links n → ℝ) (s : Phase n) : Phase n :=
  (fieldsSpeed c s.1 s.2,force c s.1 + delta P s.1)

theorem vector_lip (c : Couplings) (hP : C11 P) : LocallyLipschitz (vector c P) := by
  have hf : ContDiff ℝ 1 (fun s : Phase n => s.1) := contDiff_fst
  have hp := rhs_smooth (n := n) c
  exact hp.fst.locallyLipschitz.prodMk
    (hp.snd.locallyLipschitz.add ((delta_lip hP).comp hf.locallyLipschitz))

def energy (c : Couplings) (P : Links n → ℝ) (s : Phase n) : ℝ :=
  hamiltonian c s + P s.1.1

def Solves (c : Couplings) (P : Links n → ℝ) (z : ℝ → Phase n) : Prop :=
  ∀ t, HasDerivAt z (vector c P (z t)) t

end SeedCore.V5.B1Change

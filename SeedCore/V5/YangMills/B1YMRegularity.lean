import SeedCore.V5.YangMills.B1YMDynamics

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open scoped Matrix.Norms.Frobenius

/-! Regularność w przestrzeni fazowej. Lemat o gradiencie formułujemy
dla dowolnej przestrzeni skończenie wymiarowej z identyfikacją dualną.
W zastosowaniu identyfikacją jest udowodniona wcześniej metryka śladowa. -/

theorem differential_force_smooth {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : Y ≃L[ℝ] (Y →L[ℝ] ℝ)) {V : X → ℝ} (hV : ContDiff ℝ (1+1) V)
    (D : X → Y →L[ℝ] X) (hD : ∀ p : Y, ContDiff ℝ 1 (fun w => D w p)) :
    ContDiff ℝ 1 (fun w => -e.symm ((fderiv ℝ V w).comp (D w))) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right le_rfl
  have hv : ContDiff ℝ 1 (fun w => (fderiv ℝ V w).comp (D w)) := by
    refine contDiff_clm_apply_iff.mpr fun p => ?_
    exact hd.clm_apply (hD p)
  exact (e.symm.contDiff.comp hv).neg

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem force_smooth (c : Couplings) : ContDiff ℝ 1 (force (n := n) c) :=
  differential_force_smooth (X := Fields n) (Y := Mom n) momentumDual
    (potential_smooth c) tangent tangent_smooth

theorem rhs_smooth (c : Couplings) : ContDiff ℝ 1 (rhs (n := n) c) := by
  unfold rhs
  refine ContDiff.prodMk ?_ ((force_smooth c (n := n)).comp contDiff_fst)
  unfold fieldsSpeed
  refine ContDiff.prodMk (contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_)
    (ContDiff.prodMk (contDiff_snd.comp contDiff_snd)
      (ContDiff.const_smul (-Complex.I) ((dirac_smooth c (n := n)).comp contDiff_fst)))
  have he : ContDiff ℝ 1 (fun s : Phase n => (s.2.1 a x).val) :=
    colorSpace.subtypeL.contDiff.comp
      (show ContDiff ℝ 1 (fun s : Phase n => s.2.1 a x) by fun_prop)
  exact ContDiff.const_smul (-Complex.I)
    (he.mul (show ContDiff ℝ 1 (fun s : Phase n => s.1.1 a x) by fun_prop))


end SeedCore.V5.B1YM

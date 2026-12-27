import SeedCore.V5.YangMills.B1GeneralRate
import SeedCore.V5.YangMills.B1ModifiedHamilton
import SeedCore.V5.YangMills.B1RestrictGaugeEnergy
import SeedCore.V5.YangMills.B1RestrictCapRegular

/-!
Regularity in the very norms used in the global ODE. On a plaquette
the cap is evaluated on the Frobenius trace defect 2 − Re tr.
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

namespace SeedCore.V5.B1General

variable {n : Fin 3 → ℕ}

open B1Restrict.Regular (C11 smooth_pair_lip compose_clm_smooth)
open Set Metric
variable [∀ a, NeZero (n a)] {W : Links n → ℝ}
open B1Bridge
open B1Change (delta delta_pair vel Solves)

open B1Restrict (capEnergy capAngle faceSum wilsonEnergy)
open B1Change (Invariant)

theorem face_regular (a b : Fin 3) (x : Sites n) :
    ContDiff ℝ 2 (fun U : Links n => wilsonPlaquetteAction U a b x) := by
  have h (i : Fin 3) (y : Sites n) : ContDiff ℝ 2 (fun U : Links n => U i y) := by fun_prop
  change ContDiff ℝ 2 (fun U : Links n => ((2 : ℕ) : ℝ) - reTrace (plaquette U a b x))
  exact contDiff_const.sub (reTrace.contDiff.comp
    ((((h a x).mul (h b (after a x))).mul
      (daggerMap.contDiff.comp (h a (after b x)))).mul
      (daggerMap.contDiff.comp (h b x))))

theorem face_sum {f : ℝ → ℝ} (hf : C11 f) (q : ℝ) :
    C11 (fun U : Links n => faceSum (fun a b x => f (wilsonPlaquetteAction U a b x)) /
      (4 * q^2)) := by
  simp only [faceSum,div_eq_inv_mul]
  refine C11.scale (C11.sum Finset.univ fun a => C11.sum Finset.univ fun b =>
    C11.sum Finset.univ fun x => ?_) _
  exact hf.comp (face_regular a b x)

theorem regular_wilson (q : ℝ) : C11 (wilsonEnergy (n := n) q) :=
  face_sum (f := id) (C11.of_two contDiff_id) q

theorem regular_cap (q : ℝ) : C11 (capEnergy (n := n) q) :=
  face_sum B1Restrict.Regular.capAngle_c11 q

theorem regular_correction (hW : C11 W) (q : ℝ) :
    C11 (correction (rescale q W)) := by
  have h := (hW.scale (q^2)).add ((regular_wilson (n := n) 1).scale (-1))
  unfold correction rescale
  simpa only [neg_one_mul,sub_eq_add_neg] using h

theorem invariant_cap (q : ℝ) : Invariant (capEnergy (n := n) q) :=
  fun g => B1Restrict.Gauge.cap_invariant q g.val g.unitary

theorem invariant_correction (hW : Invariant W) (q : ℝ) :
    Invariant (correction (rescale q W)) := by
  intro g U
  rw [correction,rescale,hW,B1Restrict.Gauge.wilson_invariant 1 g.val g.unitary]
  rfl

end SeedCore.V5.B1General

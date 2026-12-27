import SeedCore.V5.Unification.GrowthUMatter
import SeedCore.V5.YangMills.B1YMHomogeneous

/-!
Empty matter sector of the common Hamiltonian. For the counterexamples
it is important to check the actual force defined through the Fréchet
derivative. Its value on the zero-spinor slice is the 36A force.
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
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem vEnergy_C1 (d : Model ι) :
    ContDiff ℝ 1 (vEnergy (n := n) d) := by
  have hb : ContDiff ℝ 1 (bare (n := n) (ι := ι)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_const)
  have hv (i : ι) : ContDiff ℝ 1 (fun w : Config n ι => linksAt d w i) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
    have hr : ContDiff ℝ 1 (fun w : Config n ι => gridLink (d.Q i) w.2.1 a x) := by
      have hofR : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      unfold gridLink fourierPhase
      fun_prop
    have hc : ContDiff ℝ 1 (star : ℂ → ℂ) := Complex.conjCLE.contDiff
    exact (hc.comp hr).smul (show ContDiff ℝ 1 (fun w : Config n ι => w.1.1 a x) by fun_prop)
  refine ContDiff.add ((bosonic_smooth d.c).comp hb)
    (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
  simp only [term_eq]
  exact (term_smooth d i).comp ((hv i).prodMk ((contDiff_snd.comp contDiff_fst).prodMk
    (show ContDiff ℝ 1 (fun w : Config n ι => w.2.2 i) by fun_prop)))

theorem empty_force (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    forceU d ((U,Φ),A,0) = force d.c (U,Φ,0) := by
  let v : Config n ι := ((U,Φ),A,0)
  let w : Fields n := (U,Φ,0)
  apply metric_ext
  intro p
  have heq : (fun r : ℝ => vEnergy d (v + r • push v p)) =
      (fun r : ℝ => potential d.c (w + r • tangent w p)) := by
    funext r
    simp [vEnergy,potential,matterTerm,matter,jrEnergy,v,w,push_apply,tangent_apply,
      vacuum_inner,bare]
  have hv : HasDerivAt (fun r : ℝ => v + r • push v p) (push v p) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add v).congr_deriv (one_smul ℝ _)
  have hw : HasDerivAt (fun r : ℝ => w + r • tangent w p) (tangent w p) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add w).congr_deriv (one_smul ℝ _)
  have hv' := (((vEnergy_C1 d).differentiable one_ne_zero
    (v + (0 : ℝ) • push v p)).hasFDerivAt.comp_hasDerivAt 0 hv)
  have hw' := (potential_deriv d.c (w + (0 : ℝ) • tangent w p)).comp_hasDerivAt 0 hw
  simp only [Function.comp_def, zero_smul, add_zero] at hv' hw'
  rw [heq] at hv'
  change metric (forceU d v) p = metric (force d.c w) p
  rw [forceU_pair, force_pair]
  exact congrArg (fun r : ℝ => -r) (hv'.unique hw')

omit [Fintype ι] in
theorem empty_spin (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n) (i : ι) :
    spinH d ((U,Φ),A,0) i = 0 := by
  have hz : onSpin (massOp d.mode) 0 = 0 := map_zero (spinMap (mass_linear d.mode))
  have hi (M : Mat2) : isoActSpinor M 0 = 0 := map_zero (isoTensor M)
  let V := parallelLink (d.Q i) U A
  change dirac {d.c with gY := 0} (V,Φ,0) + (fun x => onsiteY d.mode (d.y i) (Φ x) 0) = 0
  rw [vacuum_dirac]
  simp [onsiteY,hz,hi]
  rfl

theorem empty_current (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    currentR d ((U,Φ),A,0) = 0 := by
  funext a x
  simp [currentR, jrNumber_eval, bondAt, jrBond, vacuum_inner]

theorem empty_potential (d : Model ι) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    vEnergy d ((U,Φ),A,0) = bosonic d.c (U,Φ,0) := by
  simp [vEnergy, bare, matterTerm, vacuum_inner]

theorem empty_density : jrDensity 0 = 0 := by
  have h := (jrInner_self 0).symm.trans (vacuum_inner 0)
  simpa only [Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re h

end SeedCore.V5.GrowthU

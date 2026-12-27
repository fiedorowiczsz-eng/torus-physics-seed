import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1YMRegularity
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

open scoped ENat
variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} {k : WithTop ℕ∞}

theorem linksAt_smooth (d : Model ι) (i : ι) :
    ContDiff ℝ k (fun w : Config n ι => linksAt d w i) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
  have hstar : ContDiff ℝ k (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hp : ContDiff ℝ k (fun w : Config n ι => gridLink (d.Q i) w.2.1 a x) := by
    unfold gridLink fourierPhase
    have hc : ContDiff ℝ k ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    fun_prop
  exact (hstar.comp hp).smul (show ContDiff ℝ k (fun w : Config n ι => w.1.1 a x) by fun_prop)

variable [∀ a, NeZero (n a)]

theorem spinH_smooth (d : Model ι) (i : ι) :
    ContDiff ℝ k (fun w : Config n ι => spinH d w i) := by
  let c : Couplings := { d.c with gY := 0 }
  have hb : ContDiff ℝ k (fun w : Config n ι => (linksAt d w i,w.1.2,w.2.2 i)) :=
    (linksAt_smooth _ _).prodMk (by fun_prop)
  have hl : SpinLinear (massOp d.mode) := by
    cases d.mode
    · exact axial_linear
    · exact betaSpin_linear
  refine (ContDiff.comp (dirac_smooth c) hb).add (contDiff_pi.mpr fun x => ?_)
  have hφ : ContDiff ℝ k (fun w : Config n ι => (w.1.2 x).val) :=
    colorSpace.subtypeL.contDiff.comp
      (show ContDiff ℝ k (fun w : Config n ι => w.1.2 x) by fun_prop)
  exact ContDiff.const_smul (d.y i : ℂ) ((isoTensor.contDiff.comp hφ).clm_apply
    ((spinMap hl).contDiff.comp (show ContDiff ℝ k (fun w : Config n ι => w.2.2 i x) by fun_prop)))

theorem matterTerm_smooth (d : Model ι) (i : ι) :
    ContDiff ℝ k (fun w : Config n ι => matterTerm d w i) := by
  change ContDiff ℝ k (fun w : Config n ι => ∑ x, jrReal (w.2.2 i x) (spinH d w i x))
  refine ContDiff.sum fun x _ => ContDiff.clm_apply ?_ (contDiff_pi.mp (spinH_smooth d i) x)
  exact jrReal.contDiff.comp (show ContDiff ℝ k (fun w : Config n ι => w.2.2 i x) by fun_prop)

theorem vEnergy_smooth (d : Model ι) : ContDiff ℝ k (vEnergy (n := n) d) := by
  exact ((bosonic_smooth d.c).comp (show ContDiff ℝ k (bare (n := n) (ι := ι)) by
    unfold bare; fun_prop)).add (contDiff_const.mul (ContDiff.sum fun i _ => matterTerm_smooth d i))

theorem vEnergy_deriv (d : Model ι) (w : Config n ι) :
    HasFDerivAt (vEnergy d) (fderiv ℝ (vEnergy d) w) w :=
  ((vEnergy_smooth d (k := 1)).differentiable one_ne_zero w).hasFDerivAt

theorem forceU_smooth (d : Model ι) :
    ContDiff ℝ 1 (forceU (n := n) d) := by
  refine differential_force_smooth (X := Config n ι) (Y := Mom n) momentumDual
    (vEnergy_smooth d) push ?_
  intro p
  change ContDiff ℝ 1 (fun w : Config n ι => push w p)
  simp only [push_apply,linkSpeed]
  refine ContDiff.prodMk (ContDiff.prodMk ?_ contDiff_const) contDiff_const
  exact contDiff_pi.mpr fun a => contDiff_pi.mpr fun x =>
    ContDiff.const_smul (-Complex.I) (contDiff_const.mul
      (show ContDiff ℝ 1 (fun w : Config n ι => w.1.1 a x) by fun_prop))

end SeedCore.V5.Product

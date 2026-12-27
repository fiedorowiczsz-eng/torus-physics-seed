import SeedCore.V5.Unification.UniSmooth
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open scoped ENat

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {k : WithTop ℕ∞}

theorem current_component_smooth (d : Model ι) (i : ι) (a : Fin 3) (x : Sites n) :
    ContDiff ℝ k (fun w : Config n ι =>
      jrNumberCurrent d.c.r (linksAt d w i) (w.2.2 i) a x) := by
  have hp (y : Sites n) : ContDiff ℝ k (fun w : Config n ι => w.2.2 i y) := by fun_prop
  have hu := contDiff_pi.mp (contDiff_pi.mp
    (linksAt_smooth (n := n) (k := k) d i) a) x
  have hh := (isoTensor.contDiff.comp hu).clm_apply
    ((spinMap (hop_linear d.c.r 1 a)).contDiff.comp (hp (after a x)))
  have he (w : Config n ι) :
      jrNumberCurrent d.c.r (linksAt d w i) (w.2.2 i) a x =
        jrReal (w.2.2 i x) (Complex.I • isoActSpinor (linksAt d w i a x)
          (onSpin (hop d.c.r 1 a) (w.2.2 i (after a x)))) := by
    rw [jrNumberCurrent,jrCurrent_eval,one_mul,jrBond,← jrInner_smul]
    rfl
  simp only [he]
  exact (jrReal.contDiff.comp (hp x)).clm_apply (ContDiff.const_smul Complex.I hh)

theorem currentR_smooth (d : Model ι) : ContDiff ℝ k (currentR (n := n) d) := by
  refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x =>
    ContDiff.mul contDiff_const (ContDiff.sum fun i _ => ?_)
  exact contDiff_const.mul (current_component_smooth d i a x)

/-- Every configuration has a smooth neighbourhood in the ambient space.
The field strength may be arbitrary and the matter links need not have unit determinant. -/
theorem speed_smooth (d : Model ι) : ContDiff ℝ 1 (speed (n := n) d) := by
  have hMag : ContDiff ℝ 1 (magnetic (n := n)) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
    simp only [magnetic, coDiv, diff, flux, Fin.sum_univ_three]
    fun_prop
  have hm : ContDiff ℝ 1 (fun s : World n ι => magnetic s.1.2.1) :=
    hMag.comp (show ContDiff ℝ 1 (fun s : World n ι => s.1.2.1) by fun_prop)
  have he (a : Fin 3) (x : Sites n) :
      ContDiff ℝ 1 (fun s : World n ι => (s.2.1.1 a x).val) :=
    colorSpace.subtypeL.contDiff.comp
      (show ContDiff ℝ 1 (fun s : World n ι => s.2.1.1 a x) by fun_prop)
  unfold speed
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ((forceU_smooth d).comp contDiff_fst)
    (hm.sub ((currentR_smooth d).comp contDiff_fst)))
  refine ContDiff.prodMk (ContDiff.prodMk ?_
    (show ContDiff ℝ 1 (fun s : World n ι => s.2.1.2) by fun_prop)) ?_
  · refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
    exact ContDiff.const_smul (-Complex.I) ((he a x).mul
      (show ContDiff ℝ 1 (fun s : World n ι => s.1.1.1 a x) by fun_prop))
  · exact ContDiff.prodMk (show ContDiff ℝ 1 (fun s : World n ι => -s.2.2) by fun_prop)
      (contDiff_pi.mpr fun i => ContDiff.const_smul (-Complex.I)
        ((spinH_smooth d i).comp contDiff_fst))

end SeedCore.V5.Product

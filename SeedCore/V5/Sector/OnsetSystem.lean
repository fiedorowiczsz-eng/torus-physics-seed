import SeedCore.V5.Unification.UniPullback
import SeedCore.V5.Sector.RadialUData
import SeedCore.V5.Unification.UniProjection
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

namespace SeedCore.V5.Onset

open SeedCore.V5.Product
open Filter Topology

open SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def permute (s : RadialState n) : State2 n := ((s.1.2,s.1.1),s.2.1)

def system (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) : RadialState n :=
  (((-Complex.I) • radialDW b c.m c.r c.gY (-q) s.2.1.1 s.2.2.1 s.1.1,
    (-Complex.I) • radialDW b c.m c.r (-c.gY) q s.2.1.1 s.2.2.1 s.1.2),
    (speed2 c.m c.r q (permute s)).2,(s.2.2.2,kg c b s.1.1 s.1.2 s.2.2.1))

def Solves (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → RadialState n) :=
  ∀ t, HasDerivAt z (system c b q (z t)) t

theorem solves_iff (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → RadialState n) :
    Solves c b q z ↔ RadialSystem c b q (fun t => (z t).1.1) (fun t => (z t).1.2)
      (fun t => (z t).2.1.1) (fun t => (z t).2.1.2)
      (fun t => (z t).2.2.1) (fun t => (z t).2.2.2) := by
  simp only [Solves,system,RadialSystem,DWMaxwell,speed2,permute,derivative_prod_iff,
    hasDerivAt_pi,Pi.smul_apply,Pi.neg_apply]
  constructor
  · intro h
    exact ⟨⟨fun t => (h t).1.1,fun t => (h t).1.2,fun t => (h t).2.1.1,
      fun t => (h t).2.1.2⟩,fun t => (h t).2.2.1,fun t => (h t).2.2.2⟩
  · rintro ⟨⟨hp,hd,ha,he⟩,hf,hm⟩ t
    exact ⟨⟨hp t,hd t⟩,⟨ha t,he t⟩,hf t,hm t⟩

omit [∀ a, NeZero (n a)] in
theorem moment_smooth (b : Mode) : ContDiff ℝ 1 (moment b) := by
  have hr : ContDiff ℝ 1 (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have hs : ContDiff ℝ 1 (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  change ContDiff ℝ 1 (fun p => moment b p)
  cases b <;> simp only [moment,massOp,axial,betaSpin,diracInner,pairInner] <;> fun_prop

theorem kg_smooth (c : Couplings) (b : Mode) :
    ContDiff ℝ 1 (fun s : RadialState n => kg c b s.1.1 s.1.2 s.2.2.1) := by
  refine contDiff_pi.mpr fun x => ?_
  have h1 := (moment_smooth b).comp
    (show ContDiff ℝ 1 (fun s : RadialState n => s.1.1 x) by fun_prop)
  have h2 := (moment_smooth b).comp
    (show ContDiff ℝ 1 (fun s : RadialState n => s.1.2 x) by fun_prop)
  refine ContDiff.sub ?_ (contDiff_const.mul (h1.sub h2))
  simp only [lap,RadialU.slope,Fin.sum_univ_three]
  fun_prop

theorem system_smooth (c : Couplings) (b : Mode) (q : ℝ) :
    ContDiff ℝ 1 (system (n := n) c b q) := by
  have hh := (chiralSpeed_contDiff c.m c.r 0 q).comp
    (show ContDiff ℝ 1 (permute (n := n)) by unfold permute; fun_prop)
  have hp := hh.fst.snd
  have hd := hh.fst.fst
  simp only [Function.comp_def,chiralSpeed,neg_zero,chiralDW_zero,permute] at hp hd
  have ht (y : ℝ) (P : RadialState n → DiracField n) (hP : ContDiff ℝ 1 P) :
      ContDiff ℝ 1 (fun s : RadialState n => (-Complex.I) •
        (fun x => ((y * s.2.2.1 x : ℝ) : ℂ) • massOp b (P s x))) := by
    refine ContDiff.const_smul _ (contDiff_pi.mpr fun x => ?_)
    have hv := contDiff_pi.mp hP x
    have hc : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    cases b <;> simp only [massOp,axial,betaSpin] <;> fun_prop
  have hw := (hp.add (ht c.gY (fun s => s.1.1) (by fun_prop))).prodMk
    (hd.add (ht (-c.gY) (fun s => s.1.2) (by fun_prop)))
  have he (y e : ℝ) (s : RadialState n) (P : DiracField n) :
      radialDW b c.m c.r y e s.2.1.1 s.2.2.1 P =
        diracWilsonH c.m c.r e s.2.1.1 P +
         fun x => ((y * s.2.2.1 x : ℝ) : ℂ) • massOp b (P x) := rfl
  change ContDiff ℝ 1 (fun s : RadialState n => system c b q s)
  simp only [system,he,smul_add]
  exact hw.prodMk (hh.snd.prodMk
    ((show ContDiff ℝ 1 (fun s : RadialState n => s.2.2.2) by fun_prop).prodMk
      (kg_smooth c b)))

end SeedCore.V5.Onset

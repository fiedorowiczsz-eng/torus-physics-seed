import SeedCore.V5.Witness.TwistField
import SeedCore.V5.Sector.UniRotMaxwell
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

end SeedCore.V5.Product

namespace SeedCore.V5.Twist

open SeedCore.V5.Product SeedCore.V5.PullGrid
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

open SeedCore.V5.GaugeU SeedCore.V5.RadialU

variable {q C : ℝ} {a : SeedPair} (ha : normSq a = 1)

/-- This state is specified by the amplitude alone, before solving the Cauchy problem. -/
def startAt (c : Couplings) (b : Mode) (q C : ℝ) :=
  storeAt ha (quartet c b q) (initial C)

def liftAt (c : Couplings) (b : Mode) (s : Orbit (strength q C)) :=
  storeAt ha (quartet c b q) ∘ s.sample

theorem Orbit.number (c : Couplings) (b : Mode) (s : Orbit (strength q C)) (t : ℝ) :
    particles (quartet c b q) (liftAt ha c b s t) = 72 * C^2 := by
  let d := quartet c b q
  refine (particles_invariant d (axisGauge (fun _ => ha)) 0 (storePair (s.sample t))).trans ?_
  simp only [storePair,frozen,d,sample,lock_particles,density,modulus,Finset.sum_const,
    Finset.card_univ,box_card,nsmul_eq_mul]
  norm_num
  ring

theorem Orbit.current (c : Couplings) (b : Mode) (s : Orbit (strength q C)) (hr : c.r = 0)
    (hq : q ≠ 0) : currentR (quartet c b q) (liftAt ha c b s 0).1 = stripe (q * C^2) := by
  let d := quartet c b q
  refine (currentR_invariant d (axisGauge (fun _ => ha)) 0 (storePair (s.sample 0)).1).trans ?_
  refine Eq.trans ?_ (s.initial_current hq)
  funext j x
  simp only [storePair,d,frozen,currentR_lock,hr,Pi.smul_apply,smul_eq_mul]

theorem single_energy {q : ℝ} (hq : q ≠ 0) (b : Bool) (C : ℝ) :
    matterEnergy 0 0 (charge q b) (0 : LinkArray box) (particle b C) =
      36 * (C^2 * Real.sin pitch) := by
  have he (x : Pt) := mode hq b 0 C x
  simp only [zero_div,stripe_zero,add_zero] at he
  have hd (ψ : DiracSpinor) (v : ℝ) : (diracInner ψ ((v : ℂ) • ψ)).re = v * diracDensity ψ := by
    have hh : diracInner ψ ((v : ℂ) • ψ) = (v : ℂ) * diracInner ψ ψ := by
      simp only [diracInner,Prod.smul_fst,Prod.smul_snd,pairInner_smul_right,mul_add]
    rw [hh,diracInner_self,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [matterEnergy,he,hd,density,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Finset.sum_const,Finset.card_univ,box_card,nsmul_eq_mul]
  norm_num
  ring

theorem spin_energy {q : ℝ} (hq : q ≠ 0) (C : ℝ) :
    twoSpeciesTotalEnergy 0 0 q (initial C).1.1 (initial C).1.2
      (initial C).2.1 (initial C).2.2 = 72*C^2 * Real.sin pitch := by
  change emEnergy (0 : LinkArray box) 0 +
    matterEnergy 0 0 (charge q false) 0 (particle false C) +
    matterEnergy 0 0 (charge q true) 0 (particle true C) = _
  rw [single_energy hq,single_energy hq]
  simp [emEnergy,flux]
  ring

end SeedCore.V5.Twist

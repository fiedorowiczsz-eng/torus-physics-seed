import SeedCore.V5.Charge.UniRankJet
import SeedCore.V5.Charge.UniRankResponse
import SeedCore.V5.Charge.ChargeCDataLift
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

namespace SeedCore.V5.Recovery

open SeedCore.V5.Product SeedCore.V5.ChargeC
open SeedCore.L5_DiracMaxwellTwoSpecies
open Real (pi)
open Filter hiding pi join
open Topology

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ j, NeZero (n j)]

def amplitudes (d : Model ι) (F : SiteEncoding n ι) (P D : DiracField n)
    (a : Fin 3) (x : Sites n) : Amplitudes ι :=
  ((fun i => jrInner (onData F P D i x)
    (onSpin (hop d.c.r 1 a) (onData F P D i (after a x)))),
    star (diracInner (P x) (hop d.c.r 1 a (P (after a x)))) +
      diracInner (D x) (hop d.c.r 1 a (D (after a x))))

def error (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι)
    (P D : DiracField n) (E A : LinkArray n) : LinkArray n :=
  discrepancy d q (dataWorld F Φ P D A E) ((D,P),A,E)

theorem measured (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι)
    (P D : DiracField n) (E A : LinkArray n) (a : Fin 3) (x : Sites n) :
    error d q Φ F P D E A a x = response d q (A a x) (amplitudes d F P D a x) := by
  have hh (t : ℝ) (w : Amplitudes ι) : response d q t w =
      (∑ i, d.weight * linkSignal (d.Q i) (w.1 i) t) - linkSignal q w.2 t := rfl
  simp only [error,discrepancy,dataWorld,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,signal_JR,
    hh,amplitudes,← Finset.mul_sum]
  rw [← signal_combine,signal_DW,signal_DW,twoSpeciesCurrent]
  ring

def scan (a : Fin 3) (x : Sites n) (t : ℝ) : LinkArray n :=
  fun i y => if i = a ∧ y = x then t else 0

omit [∀ j, NeZero (n j)] in
@[simp] theorem scan_zero (a : Fin 3) (x : Sites n) : scan a x 0 = 0 := by
  funext i y
  simp [scan]

theorem isolate (d : Model ι) (q : ℝ) (Φ : Scalar n) (F : SiteEncoding n ι)
    (P D : DiracField n) (E : LinkArray n) (a k : Fin 3) (x : Sites n)
    (ha : k ≠ a) (hx : after k x ≠ x) (t : ℝ) :
    flux (error d q Φ F P D E (scan a x t)) a k x - flux (error d q Φ F P D E 0) a k x =
      response d q t (amplitudes d F P D a x) - response d q 0 (amplitudes d F P D a x) := by
  simp [flux,measured,scan,ha,hx]

end SeedCore.V5.Recovery

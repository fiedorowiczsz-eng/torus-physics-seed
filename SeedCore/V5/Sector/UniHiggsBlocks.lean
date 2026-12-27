import SeedCore.V5.Sector.UniHiggsData
import SeedCore.V5.Sector.UniHiggsRate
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

namespace SeedCore.V5.Response

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.V5.Polynomial (Measured measured_iff reading)
open Filter Topology

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q a : ℝ}

def uniformH (K M : ℝ) (v : DiracSpinor) : DiracSpinor :=
  (((-(1:ℝ) * K : ℝ) : ℂ) • (v.1.1,-v.1.2) + (M:ℂ) • v.2,
   ((-(-1:ℝ) * K : ℝ) : ℂ) • (v.2.1,-v.2.2) + (M:ℂ) • v.1)

theorem uniform_exact (c : Couplings) (q a : ℝ) (v : DiracSpinor) (x : Sites n) :
    diracWilsonH c.m c.r q (bias a) (fun _ => v) x = uniformH (k q a) (eff c q a) v := by
  simp only [diracWilsonH,direction,dressed c,uniformH]

def uniformRate (b : Mode) (K M y : ℝ) (v : DiracSpinor) :=
  (-Complex.I) • (uniformH K M v + (y:ℂ) • massOp b v)

theorem exact_local (c : Couplings) (b : Mode) (q a y : ℝ)
    (v : DiracSpinor) (x : Sites n) :
    (-Complex.I) • radialDW b c.m c.r y q (bias a) 1 (fun _ => v) x =
      uniformRate b (k q a) (eff c q a) y v := by
  simp only [radialDW,Pi.one_apply,mul_one,uniform_exact c,uniformRate]

theorem initial_slope (c : Couplings) (b : Mode) (q a : ℝ) (x : Sites n) :
    rate c b q x (preparation a) =
      match b with
      | .chiral => -4 * c.gY * eff c q a
      | .scalar => 0 := by
  simp only [rate,sourceRate,preparation,exact_local c,k_neg,eff_neg]
  cases b <;>
    simp [p,d,lower,pole,uniformRate,uniformH,momentRate,massOp,axial,betaSpin,diracInner,
      pairInner,Complex.mul_re,Complex.mul_im]
  ring

def shifted (b : Mode) (K M y : ℝ) (v : DiracSpinor) (t : ℝ) :=
  v + t • uniformRate b K M y v

theorem scalar_drift_p (K M y t : ℝ) :
    let v := shifted .scalar (-K) M y p t
    momentRate .scalar v (uniformRate .scalar (-K) M y v) = 4*K*(M+y)*t := by
  simp [shifted,p,pole,uniformRate,uniformH,momentRate,massOp,betaSpin,diracInner,pairInner,
    Complex.mul_re,Complex.mul_im,Complex.real_smul]
  ring

theorem scalar_drift_d (K M y t : ℝ) :
    let v := shifted .scalar K M (-y) d t
    momentRate .scalar v (uniformRate .scalar K M (-y) v) = -4*K*(M-y)*t := by
  simp [shifted,d,lower,uniformRate,uniformH,momentRate,massOp,betaSpin,diracInner,pairInner,
    Complex.mul_re,Complex.mul_im,Complex.real_smul]
  ring

end SeedCore.V5.Response

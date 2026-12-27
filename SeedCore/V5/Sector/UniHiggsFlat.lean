import SeedCore.V5.Sector.JetMeasuredFinite
import SeedCore.V5.Sector.OnsetComplete
import SeedCore.V5.Sector.RadialUDelay
import SeedCore.V5.Sector.RadialUPeriodic
import SeedCore.V5.Sector.RadialUPolarSolution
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

/-- A uniform connection with a constant holonomy angle in direction 2. -/
def bias (a : ℝ) : LinkArray n := fun i _ => if i = 2 then a else 0
def k (q a : ℝ) := Real.sin (q*a)
def eff (c : Couplings) (q a : ℝ) := c.m + c.r * (1 - Real.cos (q*a))

theorem flat (a : ℝ) :
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (bias (n := n) a) = 0 := by
  funext i j x
  simp [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,bias]

theorem choose_angle (hq : q ≠ 0) (hm : c.m ≠ 0 ∨ c.r ≠ 0) :
    ∃ a : ℝ, k q a ≠ 0 ∧ eff c q a ≠ 0 := by
  by_cases h : c.m+c.r = 0
  · have hr : c.r ≠ 0 := fun hr => hm.elim (fun h' => h' (by linarith)) (fun h' => h' hr)
    refine ⟨(Real.pi/3)/q,?_⟩
    rw [k,eff,mul_div_cancel₀ _ hq,Real.cos_pi_div_three]
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne',
      fun he => hr (by linarith)⟩
  · refine ⟨(Real.pi/2)/q,?_⟩
    simpa [k,eff,mul_div_cancel₀ _ hq,Real.sin_pi_div_two,Real.cos_pi_div_two] using h

theorem direction (q a s : ℝ) (p : SeedPair) (x : Sites n) :
    weylKin s q (bias a) (fun _ => p) x =
      ((-s * k q a : ℝ) : ℂ) • (p.1,-p.2) := by
  apply Prod.ext <;>
    simp [weylKin,covDiff,gridLink,bias,Fin.sum_univ_three,pauli,linearStep,
      fourierPhase_eq,rot,k,Complex.conj_I,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem dressed (c : Couplings) (q a : ℝ) (p : SeedPair) (x : Sites n) :
    massWilsonOp c.m c.r q (bias a) (fun _ => p) x = (eff c q a : ℂ) • p := by
  apply Prod.ext <;>
    simp [massWilsonOp,wilsonLap,gridLink,bias,Fin.sum_univ_three,
      fourierPhase_eq,rot,eff,Complex.conj_I,-Complex.ofReal_cos,-Complex.ofReal_sin] <;> ring

theorem eff_neg (c : Couplings) (q a : ℝ) : eff c (-q) a = eff c q a := by
  simp [eff,neg_mul]

theorem k_neg (q a : ℝ) : k (-q) a = -k q a := by simp [k,neg_mul]

end SeedCore.V5.Response

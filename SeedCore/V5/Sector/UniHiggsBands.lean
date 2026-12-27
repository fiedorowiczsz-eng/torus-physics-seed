import SeedCore.V5.Sector.UniHiggsContrast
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

namespace Bands

open SeedCore.V5.LightU (Site after_one after_two)

/-- A quarter turn of the Abelian link. The plaquettes are all trivial. -/
def startA (q : ℝ) : LinkArray twoSites := fun i _ => if i = 0 then (Real.pi/2)/q else 0
def zig (x : Site) : ℝ := if x 0 = 0 then 1 else -1

theorem signs (x : Site) : zig x = 1 ∨ zig x = -1 := by
  by_cases h : x 0 = 0 <;> simp [zig,h]

theorem zig_flip (x : Site) : zig (after 0 x) = -zig x := by
  have h : ∀ a : Fin (twoSites 0), a + 1 = 0 ↔ a ≠ 0 := by decide
  by_cases hx : x 0 = 0 <;> simp [zig,after,h,hx]

theorem pure (q : ℝ) :
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux (startA q) = 0 := by
  funext i j x
  simp [SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux,startA]

theorem turn_plus (hq : q ≠ 0) (x : Site) :
    gridLink q (startA q) 0 x = Complex.I := by
  simp [gridLink,startA,mul_div_cancel₀ _ hq,fourierPhase_eq,rot,
    Real.cos_pi_div_two,Real.sin_pi_div_two]

theorem turn_minus (hq : q ≠ 0) (x : Site) :
    gridLink (-q) (startA q) 0 x = -Complex.I := by
  simp [gridLink,startA,neg_mul,mul_div_cancel₀ _ hq,fourierPhase_eq,rot,
    Real.cos_pi_div_two,Real.sin_pi_div_two]

def plus (z : ℂ) (_ : Site) : SeedPair := (z,z)
def minus (z : ℂ) (x : Site) : SeedPair := (zig x * z,-(zig x * z))
def one (v : SeedPair) : DiracField twoSites := fun x => (plus v.1 x,plus v.2 x)
def two (v : SeedPair) : DiracField twoSites := fun x => (minus v.1 x,minus v.2 x)

theorem kin_plus (hq : q ≠ 0) (s : ℝ) (z : ℂ) (x : Site) :
    weylKin s (-q) (startA q) (plus z) x = (s:ℂ) • plus z x := by
  apply Prod.ext <;>
    simp [weylKin,covDiff,Fin.sum_univ_three,twoSites_before,after_one,after_two,
      turn_minus hq,plus,pauli,linearStep,Complex.conj_I]
    <;> simp [gridLink,startA,fourierPhase_eq,rot] <;> ring_nf <;> simp [Complex.I_sq]

theorem kin_minus (hq : q ≠ 0) (s : ℝ) (z : ℂ) (x : Site) :
    weylKin s q (startA q) (minus z) x = (-(s:ℂ)) • minus z x := by
  apply Prod.ext <;>
    simp [weylKin,covDiff,Fin.sum_univ_three,twoSites_before,after_one,after_two,
      turn_plus hq,minus,zig_flip,pauli,linearStep,Complex.conj_I]
    <;> simp [gridLink,startA,fourierPhase_eq,rot] <;> ring_nf <;> simp [Complex.I_sq]

theorem mass_plus (hq : q ≠ 0) (m r : ℝ) (z : ℂ) (x : Site) :
    massWilsonOp m r (-q) (startA q) (plus z) x = ((m+r : ℝ):ℂ) • plus z x := by
  apply Prod.ext <;>
    simp [massWilsonOp,wilsonLap,Fin.sum_univ_three,twoSites_before,after_one,after_two,
      turn_minus hq,plus,Complex.conj_I] <;> simp [gridLink,startA,fourierPhase_eq,rot] <;> ring

theorem mass_minus (hq : q ≠ 0) (m r : ℝ) (z : ℂ) (x : Site) :
    massWilsonOp m r q (startA q) (minus z) x = ((m+r : ℝ):ℂ) • minus z x := by
  apply Prod.ext <;>
    simp [massWilsonOp,wilsonLap,Fin.sum_univ_three,twoSites_before,after_one,after_two,
      turn_plus hq,minus,zig_flip,Complex.conj_I] <;> simp [gridLink,startA,fourierPhase_eq,rot] <;> ring

end Bands

end SeedCore.V5.Response

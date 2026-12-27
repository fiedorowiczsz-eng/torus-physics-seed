import SeedCore.V5.Sector.RadialURate
import SeedCore.V5.Sector.RadialUModes

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.RadialU

/-! Initially neutral orthogonal data with vanishing source at every
site. The obstruction comes from the bare mass in the chiral model, and
from transport by the Wilson term in the scalar model. -/

namespace Delay

def P₀ : Mode → DiracField twoSites
  | .chiral => fun _ => (pole, 0)
  | .scalar => fun x => ((if x 0 = 0 then 1 else Complex.I, 0), 0)

def D₀ : Mode → DiracField twoSites
  | .chiral => fun _ => (0, lower)
  | .scalar => fun _ => (lower, 0)

theorem data (c : Couplings) (b : Mode) (x : Sites twoSites) :
    diracInner (P₀ b x) (D₀ b x) = 0 ∧ diracDensity (P₀ b x) = 1 ∧
      diracDensity (D₀ b x) = 1 ∧ source c b (P₀ b x) (D₀ b x) = 0 := by
  cases b
  · simp [P₀, D₀, pole, lower, source, moment, massOp, axial, diracInner, pairInner,
      diracDensity, normSq]
  · by_cases h : x 0 = 0 <;>
      simp [P₀, D₀, h, lower, source, moment, massOp, betaSpin, diracInner, pairInner,
        diracDensity, normSq]

theorem law (c : Couplings) (b : Mode) (q : ℝ) :
    Law (quartet c b q) (frozen (P₀ b) (D₀ b) 0 0) := by
  rw [frozen, law_lock_iff]
  funext x
  rw [twoSpeciesGauss, (data c b x).2.1, (data c b x).2.2.1]
  simp [divergence, diff]

theorem acceleration_zero {c : Couplings} (hv : vacuum c) (b : Mode) (x : Sites twoSites) :
    kg c b (P₀ b) (D₀ b) 1 x = 0 := by
  change lap (fun _ => 1) x - slope c 1 - source c b (P₀ b x) (D₀ b x) = 0
  rw [lap_const, (slope_one_iff c).mpr hv, (data c b x).2.2.2, sub_zero, sub_zero]

def mixing (c : Couplings) : Mode → ℝ
  | .chiral => 4 * c.m
  | .scalar => 2 * c.r

theorem rate (c : Couplings) (b : Mode) (q : ℝ) :
    sourceRate c b q (P₀ b) (D₀ b) 0 1 0 = -c.gY * mixing c b := by
  have hn : (after 0 (0 : Sites twoSites)) 0 ≠ 0 := by decide
  cases b <;>
    norm_num [sourceRate, momentRate, radialDW, twoSites_hamiltonian, mixing, P₀, D₀,
      pole, lower, hn, massOp, axial, betaSpin, diracInner, pairInner, Complex.mul_re,
      Complex.mul_im] <;> ring

/-- This conclusion applies to every radial solution with the listed
initial components, with no hypothesis about the future spins. -/
theorem departure {c : Couplings} {b : Mode} {q : ℝ}
    (hg : c.gY ≠ 0) (hm : mixing c b ≠ 0)
    {P D : ℝ → DiracField twoSites} {A E : ℝ → LinkArray twoSites}
    {φ πh : ℝ → Sites twoSites → ℝ} (hs : RadialSystem c b q P D A E φ πh)
    (hp : P 0 = P₀ b) (hd : D 0 = D₀ b) (ha : A 0 = 0) (hf : φ 0 = 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ φ t ≠ 1 := by
  have hx : sourceRate c b q (P 0) (D 0) (A 0) (φ 0) 0 ≠ 0 := by
    rw [hp, hd, ha, hf, rate]
    exact mul_ne_zero (neg_ne_zero.mpr hg) hm
  simpa only [hf] using hs.departure_of_rate hx hε

end Delay

end SeedCore.V5.RadialU

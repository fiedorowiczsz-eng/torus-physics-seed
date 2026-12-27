import SeedCore.V5.Sector.UniHiggsFlat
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

open SeedCore.V5.B1Restrict (currentAligned_iff densityAligned_iff)
open SeedCore.V5.Polynomial (balance_iff)
open SeedCore.L5_DiracMaxwellTwoSpecies

def p : DiracSpinor := (pole,0)
def d : DiracSpinor := (0,lower)

def preparation (a : ℝ) : RadialState n := ((fun _ => p,fun _ => d),(bias a,0),1,0)

theorem data (c : Couplings) (b : Mode) :
    diracInner p d = 0 ∧ diracDensity p = 1 ∧ diracDensity d = 1 ∧
    diracInner p (massOp b d) = 0 ∧ moment b p = 0 ∧ moment b d = 0 ∧
    source c b p d = 0 := by
  cases b <;> simp [p,d,lower,pole,diracDensity,normSq,diracInner,pairInner,moment,
    massOp,axial,betaSpin,source]

theorem bond (r : ℝ) (i : Fin 3) : mixedCoeff r i p d = star (mixedCoeff r i d p) := by
  fin_cases i <;> simp [p,d,lower,pole,mixedCoeff,diracInner,hop,pairInner,pauli,linearStep]

theorem all_initial (hv : vacuum c) (b : Mode) (q a : ℝ) {u : SeedPair}
    (hu : normSq u = 1) : Measured c b q u (preparation (n := n) a) := by
  obtain ⟨ho,_,_,hm,hp,hd,_⟩ := data c b
  refine ⟨(currentAligned_iff hu _ _ _ _ _).mpr (fun i _ => bond _ i),
    (densityAligned_iff hu _ _).mpr (fun _ => ho),(balance_iff hu _ _ _ _).mpr ?_⟩
  intro x
  refine ⟨?_,Or.inr hm⟩
  change _ = c.gY * (moment b d - moment b p)
  rw [hp,hd,sub_zero,mul_zero]
  rcases hv with h|h <;> simp [h]

theorem neutral (c : Couplings) (b : Mode) (q a : ℝ) :
    Law (quartet c b q) (toWorld (preparation (n := n) a)) := by
  rw [toWorld,law_lock_iff]
  funext x
  simp [preparation,twoSpeciesGauss,divergence,diff,(data c b).2.1,(data c b).2.2.1]

theorem initial_zero (hv : vacuum c) (b : Mode) (x : Sites n) :
    kg c b (fun _ => p) (fun _ => d) 1 x = 0 := by
  change lap (fun _ => 1) x - slope c 1 - source c b p d = 0
  rw [lap_const,(slope_one_iff c).mpr hv,(data c b).2.2.2.2.2.2,sub_zero,sub_zero]

end SeedCore.V5.Response

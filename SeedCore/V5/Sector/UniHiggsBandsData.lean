import SeedCore.V5.Sector.UniHiggsBands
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

open SeedCore.V5.B1Restrict (currentAligned_iff densityAligned_iff)
open SeedCore.V5.Polynomial (balance_iff)
open SeedCore.L5_DiracMaxwellTwoSpecies

def seed (q : ℝ) : RadialState twoSites := ((one pole,two lower),(startA q,0),1,0)

theorem tests (b : Mode) (x : Site) :
    diracInner (one pole x) (two lower x) = 0 ∧ diracDensity (one pole x) = 2 ∧
    diracDensity (two lower x) = 2 ∧ diracInner (one pole x) (massOp b (two lower x)) = 0 ∧
    moment b (one pole x) = 0 ∧ moment b (two lower x) = 0 := by
  rcases signs x with h|h <;> cases b <;>
    norm_num [one,two,plus,minus,h,pole,lower,diracDensity,normSq,
      diracInner,pairInner,moment,massOp,axial,betaSpin]

theorem empty_source (c : Couplings) (b : Mode) (x : Site) :
    source c b (one pole x) (two lower x) = 0 := by
  obtain ⟨_,_,_,_,hp,hd⟩ := tests b x
  simp [source,hp,hd]

theorem current (r : ℝ) (i : Fin 3) (x y : Site) :
    mixedCoeff r i (one pole x) (two lower y) =
      star (mixedCoeff r i (two lower x) (one pole y)) := by
  fin_cases i <;>
    simp [one,two,plus,minus,pole,lower,mixedCoeff,diracInner,hop,pairInner,pauli,linearStep]

theorem measure (hv : vacuum c) (b : Mode) (q : ℝ) {u : SeedPair}
    (hu : normSq u = 1) : Measured c b q u (seed q) := by
  refine ⟨(currentAligned_iff hu _ _ _ _ _).mpr (fun i x => current _ i x _),
    (densityAligned_iff hu _ _).mpr (fun x => (tests b x).1),
    (balance_iff hu _ _ _ _).mpr ?_⟩
  intro x
  obtain ⟨_,_,_,hm,hp,hd⟩ := tests b x
  refine ⟨?_,Or.inr hm⟩
  change _ = c.gY * (moment b (two lower x) - moment b (one pole x))
  rw [hp,hd,sub_zero,mul_zero]
  rcases hv with h|h <;> simp [h]

theorem law (c : Couplings) (b : Mode) (q : ℝ) :
    Law (quartet c b q) (toWorld (seed q)) := by
  rw [toWorld,law_lock_iff]
  funext x
  obtain ⟨_,hp,hd,_⟩ := tests b x
  simp [seed,twoSpeciesGauss,divergence,diff,hp,hd]

theorem kg_zero (hv : vacuum c) (b : Mode) (x : Site) :
    kg c b (one pole) (two lower) 1 x = 0 := by
  change lap (fun _ => 1) x - slope c 1 - source c b _ _ = 0
  rw [lap_const,(slope_one_iff c).mpr hv,empty_source,sub_zero,sub_zero]

end Bands

end SeedCore.V5.Response

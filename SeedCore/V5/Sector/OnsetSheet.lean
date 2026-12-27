import SeedCore.V5.Sector.OnsetSystem
import SeedCore.V5.Sector.OnsetSpin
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

open SeedCore.V5.Slab SeedCore.V5.LightU SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies

abbrev RState := RadialState twoSites

def spinProjection (p : DiracField twoSites) : Amp := fun x => ((p x).1.1,(p x).2.1)

def restrictSheet (s : RState) : RState :=
  ((up (spinProjection s.1.1),up (spinProjection s.1.2)),
    (sheet (s.2.1.1 2),sheet (s.2.1.2 2)),s.2.2)

def slabProj : RState →L[ℝ] RState :=
  LinearMap.toContinuousLinearMap
    { toFun := restrictSheet
      map_add' := by
        intro s w
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
        · funext x
          simp [restrictSheet,spinProjection,up,plus]
        · funext x
          simp [restrictSheet,spinProjection,up,plus]
        · funext j x
          by_cases h : j = 2 <;> simp [restrictSheet,sheet,h]
        · funext j x
          by_cases h : j = 2 <;> simp [restrictSheet,sheet,h]
      map_smul' := by
        intro c s
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
        · funext x
          simp [restrictSheet,spinProjection,up,plus]
        · funext x
          simp [restrictSheet,spinProjection,up,plus]
        · funext j x
          by_cases h : j = 2 <;> simp [restrictSheet,sheet,h]
        · funext j x
          by_cases h : j = 2 <;> simp [restrictSheet,sheet,h] }

theorem sine_vz (q : ℝ) (a : Plane) (x : Site) :
    vz q a x = -(Real.sin (q * a x) : ℂ) := by
  apply Complex.ext <;>
    simp [vz,gridLink,sheet,fourierPhase_eq,rot,Complex.mul_re,Complex.mul_im,
      -Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

theorem sheet_matter (b : Mode) (q y : ℝ) (a φ : Plane) (p : Amp) (x : Site) :
    (-Complex.I) • radialDW b 0 0 y q (sheet a) φ (up p) x =
    plus (waveRate b (-Real.sin (q * a x)) (y * φ x) (p x)) := by
  rw [radialDW,H_up]
  cases b <;> simp [twoH,up,plus,waveRate,offDiag,massOp,axial,betaSpin,mw,sine_vz]

theorem transverse_zero (q : ℝ) (a : Plane) (v : Amp) {j : Fin 3} (hj : j ≠ 2) (x : Site) :
    diracWilsonCurrent 0 q (sheet a) (up v) j x = 0 := by
  fin_cases j
  · simp [diracWilsonCurrent,diracCurrent,wilsonLinkCurrent,chiralLinkCurrent,up,plus,
      pairInner,pauli,linearStep]
  · simp [diracWilsonCurrent,diracCurrent,wilsonLinkCurrent,chiralLinkCurrent,up,plus,
      pairInner,pauli,linearStep]
  · exact (hj rfl).elim

theorem tangent_sheet (c : Couplings) (b : Mode) (q : ℝ) (hm : c.m = 0) (hr : c.r = 0)
    (s : RState) :
    slabProj (system c b q (slabProj s)) = system c b q (slabProj s) := by
  change restrictSheet (system c b q (restrictSheet s)) = system c b q (restrictSheet s)
  have sp (e y : ℝ) (a φ : Plane) (p : Amp) :
      up (spinProjection ((-Complex.I) • radialDW b 0 0 y e (sheet a) φ (up p))) =
        (-Complex.I) • radialDW b 0 0 y e (sheet a) φ (up p) := by
    funext x
    change plus (((-Complex.I) • radialDW b 0 0 y e (sheet a) φ (up p) x).1.1,
      ((-Complex.I) • radialDW b 0 0 y e (sheet a) φ (up p) x).2.1) =
      (-Complex.I) • radialDW b 0 0 y e (sheet a) φ (up p) x
    rw [sheet_matter]
    rfl
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · simp only [restrictSheet,system,hm,hr,sp]
  · simp only [restrictSheet,system,hm,hr,sp]
  · funext j x
    by_cases h : j = 2 <;> simp [restrictSheet,system,permute,speed2,sheet,h]
  · funext j x
    by_cases h : j = 2
    · subst j
      simp [restrictSheet,system,permute,speed2,sheet]
    · simp only [restrictSheet,system,permute,speed2,hr,sheet_magnetic,twoSpeciesCurrent]
      rw [transverse_zero _ _ _ h,transverse_zero _ _ _ h]
      simp [sheet,h]

theorem stays {c : Couplings} {b : Mode} {q : ℝ} (hm : c.m = 0) (hr : c.r = 0)
    {z : ℝ → RState} (hz : Solves c b q z) (h₀ : restrictSheet (z 0) = z 0) :
    ∀ t, restrictSheet (z t) = z t :=
  projection_invariant (system_smooth _ _ _) slabProj (tangent_sheet _ _ _ hm hr) hz h₀

end SeedCore.V5.Onset

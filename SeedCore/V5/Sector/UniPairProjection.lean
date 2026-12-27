import SeedCore.V5.Sector.UniPairMirror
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

namespace SeedCore.V5.Counterflow

open SeedCore.V5.Product SeedCore.V5.Slab SeedCore.V5.LightU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter Topology

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

def project (s : RState) : RState :=
  ((up (spinProjection s.1.1),dual (spinProjection s.1.1)),
    (sheet (s.2.1.1 2),sheet (s.2.1.2 2)),s.2.2)

def proj : RState →L[ℝ] RState :=
  LinearMap.toContinuousLinearMap
    { toFun := project
      map_add' := by
        intro s w
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
        · funext x
          simp [project,spinProjection,up,plus]
        · funext x
          simp [project,spinProjection,dual,dn,minus]
        · funext j x
          by_cases h : j = 2 <;> simp [project,sheet,h]
        · funext j x
          by_cases h : j = 2 <;> simp [project,sheet,h]
      map_smul' := by
        intro t s
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
        · funext x
          simp [project,spinProjection,up,plus]
        · funext x
          simp [project,spinProjection,dual,dn,minus]
        · funext j x
          by_cases h : j = 2 <;> simp [project,sheet,h]
        · funext j x
          by_cases h : j = 2 <;> simp [project,sheet,h] }

theorem tangent (c : Couplings) (b : Mode) (q : ℝ) (hm : c.m = 0) (hr : c.r = 0)
    (s : RState) :
    proj (system c b q (proj s)) = system c b q (proj s) := by
  change project (system c b q (project s)) = system c b q (project s)
  have spin (v : Amp) (a φ : Plane) :
      spinProjection ((-Complex.I) • radialDW b 0 0 c.gY (-q) (sheet a) φ (up v)) =
        fun x => waveRate b (Real.sin (q * a x)) (c.gY * φ x) (v x) := by
    funext x
    simp only [spinProjection,Pi.smul_apply,sheet_matter,neg_mul,Real.sin_neg,neg_neg]
    rfl
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · funext x
    simp only [project,system,hm,hr,spin,Pi.smul_apply,sheet_matter,neg_mul,Real.sin_neg,neg_neg]
    rfl
  · funext x
    simp only [project,system,hm,hr,spin,Pi.smul_apply,dual_matter]
    rfl
  · funext j x
    by_cases h : j = 2 <;> simp [project,system,permute,speed2,sheet,h]
  · funext j x
    simp only [project,system,permute,speed2,hr,sheet_magnetic,dual_current]
    by_cases h : j = 2 <;> simp [sheet,h]

theorem persists (hm : c.m = 0) (hr : c.r = 0) (hz : Solves c b q z)
    (h₀ : project (z 0) = z 0) : ∀ t, project (z t) = z t :=
  projection_invariant (system_smooth _ _ _) proj (tangent _ _ _ hm hr) hz h₀

end SeedCore.V5.Counterflow

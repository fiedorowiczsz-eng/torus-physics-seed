import SeedCore.V5.Witness.SlabOrbit
import SeedCore.V5.Unification.UniPointwise
import SeedCore.V5.YangMills.B1YMProjection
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

abbrev Twin := World twoSites (Fin 2)

def members (v : Amp) (i : Fin 2) := if i = 0 then v else flip v

def atRest (w : Variables) : Twin :=
  (((fun _ _ => 1, fun _ => fromSeed pole), sheet w.2.1, fun i => colours (members w.1 i)),
    (0,0),sheet w.2.2)

theorem legal (w : Variables) : valid (atRest w) := by
  intro j x
  simp [atRest,IsSU2Mat]

theorem abelian_neutral (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) (x : Site) :
    gaussR (duo c b q) (atRest w) x = 0 := by
  have he (v : Amp) : jrDensity (colours (flip v) x) = jrDensity (colours v x) := by
    simp only [colours,flip,(scalar_density _).1,(scalar_density _).2]
  simp [gaussR,atRest,sheet_div,Fin.sum_univ_two,duo,pol,members,he]

theorem exact_law (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    Law (duo c b q) (atRest w) := by
  refine ⟨fun x => ?_,abelian_neutral c b q w⟩
  simp [gaussSU,covDivE,atRest,bracket,colours,no_colour_density]

theorem phases (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    linksAt (duo c b q) (atRest w).1 0 =
      parallelLink (-q) (fun _ _ => 1) (sheet w.2.1) ∧
    linksAt (duo c b q) (atRest w).1 1 =
      parallelLink q (fun _ _ => 1) (sheet w.2.1) := by
  simp [linksAt,duo,pol,atRest]

theorem colour_rest (c : Couplings) (b : Mode) (q : ℝ) (w : Variables)
    (j : Fin 3) (x : Site) (K : Color) :
    colourRHS (duo c b q) (atRest w).1 j x K = 0 := by
  have hm : magneticForce (atRest w).1.1.1 j x K = 0 :=
    magnetic_flat (fun _ _ => rfl) _ _ _
  have hl : linkResponse (atRest w).1.1.1 (atRest w).1.1.2 j x K = 0 := by
    simp [atRest,linkResponse,covariantDiff,trPair]
  rw [colourRHS,hm,hl,Fin.sum_univ_two,(phases c b q w).1,(phases c b q w).2]
  change 0 + 0 + (duo c b q).weight * (jrCurrent K.val c.r _ (colours w.1) j x +
    jrCurrent K.val c.r _ (colours (flip w.1)) j x) = 0
  rw [cancel_current,mul_zero,zero_add,zero_add]

theorem scalar_rest (c : Couplings) (b : Mode) (q : ℝ) (w : Variables)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1) (x : Site) (K : Color) :
    phiRHS (duo c b q) (atRest w).1 x K = 0 := by
  have hl : adjointLaplacian (atRest w).1.1.1 (atRest w).1.1.2 x = 0 := by
    simp [atRest,adjointLaplacian,covariantDiff]
  have hp : trPair ((atRest w).1.1.2 x).val ((atRest w).1.1.2 x).val = 1 :=
    seed_length pole_unit
  rw [phiRHS,hl,hp]
  rcases hv with hv|hv <;> simp [duo,Model.y,hy,hv,sourceY,trPair]

theorem net_current (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) (j : Fin 3) (x : Site) :
    currentR (duo c b q) (atRest w).1 j x =
      q * twoSpeciesCurrent c.r q (sheet w.2.1) (up (flip w.1)) (up w.1) j x := by
  rw [currentR,Fin.sum_univ_two,(phases c b q w).1,(phases c b q w).2]
  simp [atRest,members,duo,pol,single_current,twoSpeciesCurrent]
  ring

theorem force_rest (c : Couplings) (b : Mode) (q : ℝ) (w : Variables)
    (hy : c.gY = 0) (hv : c.lam = 0 ∨ c.v ^ 2 = 1) :
    forceU (duo c b q) (atRest w).1 = 0 := by
  have h : Calibrated (duo c b q) twoSites := calibrated_model _
  refine Prod.ext ?_ ?_
  · funext j x
    apply color_ext
    intro K
    rw [h.1,colour_rest]
    simp [trPair]
  · funext x
    apply color_ext
    intro K
    rw [h.2,scalar_rest _ _ _ _ hy hv]
    simp [trPair]

end SeedCore.V5.Slab

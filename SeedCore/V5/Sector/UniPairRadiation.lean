import SeedCore.V5.Sector.UniPairProjection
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

def inductionAt (s : RState) := s.2.1.1 2 0 - s.2.1.1 2 (after 0 0)
def rateAt (s : RState) := -s.2.1.2 2 0 + s.2.1.2 2 (after 0 0)

theorem read_field (s : RState) (hs : project s = s) :
    flux s.2.1.1 2 0 0 = inductionAt s := by
  rw [← hs]
  simp only [inductionAt,project,sheet_flux]
  simp [sheet]

theorem electric_eq (hr : c.r = 0) (hz : Solves c b q z) (hp : ∀ t, project (z t) = z t)
    (t : ℝ) (x : Site) :
    HasDerivAt (fun u => (z u).2.1.2 2 x)
      (2 * ((z t).2.1.1 2 x - (z t).2.1.1 2 (after 0 x))) t := by
  have he := ((solves_iff _ _ _ _).mp hz).1.2.2.2 t 2 x
  dsimp only at he
  refine he.congr_deriv ?_
  rw [← hp t]
  simp only [hr,project,sheet_magnetic,dual_current]
  simp [sheet]

theorem wave (hr : c.r = 0) (hz : Solves c b q z) (hp : ∀ t, project (z t) = z t)
    (t : ℝ) :
    HasDerivAt (inductionAt ∘ z) (rateAt (z t)) t ∧
    HasDerivAt (rateAt ∘ z) (-4 * inductionAt (z t)) t := by
  obtain ⟨_,_,ha,_⟩ := ((solves_iff _ _ _ _).mp hz).1
  have he := electric_eq hr hz hp t
  refine ⟨((ha t 2 0).sub (ha t 2 (after 0 0))).congr_deriv ?_,
    ((he 0).neg.add (he (after 0 0))).congr_deriv ?_⟩
  · simp [rateAt]
  · rw [twoSites_twice,inductionAt]
    ring

theorem signal_exact (hr : c.r = 0) (hz : Solves c b q z) (hp : ∀ t, project (z t) = z t)
    (t : ℝ) :
    flux (z t).2.1.1 2 0 0 =
      inductionAt (z 0) * Real.cos (2*t) + rateAt (z 0) / 2 * Real.sin (2*t) := by
  let f (s : ℝ) := inductionAt (z s) * Real.cos (2*(t-s)) +
    rateAt (z s) / 2 * Real.sin (2*(t-s))
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    obtain ⟨hb,he⟩ := wave hr hz hp s
    have hh := ((hasDerivAt_id' s).const_sub t).const_mul 2
    have hc := (Real.hasDerivAt_cos (2*(t-s))).comp s hh
    have hs := (Real.hasDerivAt_sin (2*(t-s))).comp s hh
    refine ((hb.mul hc).add ((he.div_const 2).mul hs)).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [read_field _ (hp t)]
  simpa [f] using h

end SeedCore.V5.Counterflow

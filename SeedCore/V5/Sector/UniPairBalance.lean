import SeedCore.V5.Sector.UniPairProjection
import SeedCore.V5.Sector.UniPairIntensity
import SeedCore.V5.Sector.OnsetMotion
import SeedCore.V5.Sector.UniLocked
import SeedCore.V5.Sector.RadialUCriterion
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

def prepared (F W : ℝ) : RState :=
  ((up (fun _ => startSpin),dual (fun _ => startSpin)),
   (sheet (pulse F),sheet (pulse (-2 * W))),1,0)

theorem prepared_project (F W : ℝ) : project (prepared F W) = prepared F W := by
  rfl

theorem cancel (c : Couplings) (b : Mode) (q : ℝ) (s : RState) (hs : project s = s) :
    Law (quartet c b q) (toWorld s) ∧
    (∀ x, diracInner (s.1.1 x) (s.1.2 x) = 0 ∧
      diracDensity (s.1.1 x) = diracDensity (s.1.2 x) ∧
      moment b (s.1.1 x) = moment b (s.1.2 x) ∧ source c b (s.1.1 x) (s.1.2 x) = 0) ∧
    twoSpeciesCurrent 0 q s.2.1.1 s.1.2 s.1.1 = 0 := by
  rw [← hs]
  simp only [project]
  refine ⟨?_,fun x => ?_,funext fun j => funext fun x => dual_current _ _ _ j x⟩
  · rw [toWorld,law_lock_iff]
    funext x
    rw [twoSpeciesGauss,sheet_div,(dual_neutral _ x).2]
    simp
  · exact ⟨(dual_neutral _ x).1,(dual_neutral _ x).2,dual_expectation _ _ x,
      by rw [RadialU.source, dual_expectation, sub_self,mul_zero]⟩

theorem frozen_response (hv : vacuum c) (hz : Solves c b q z) (hp : ∀ t, project (z t) = z t)
    {F W : ℝ} (hi : z 0 = prepared F W) (t : ℝ) :
    (z t).2.2.1 = 1 ∧ (z t).2.2.2 = 0 := by
  have hh := (solves_iff _ _ _ _).mp hz
  obtain ⟨hs,he⟩ := (hh.frozen_iff (by rw [hi]; rfl) (by rw [hi]; rfl)).mpr
    ((balance_vacuum_iff hv _ _ _).mpr (Or.inr (fun u x =>
      ((cancel c b q _ (hp u)).2.1 x).2.2.1)))
  exact ⟨congrFun hs t,congrFun he t⟩

theorem spin_rate (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (hp : ∀ t, project (z t) = z t) (x : Site) (t : ℝ) :
    HasDerivAt (pos z x) (waveRate b (angle q z x t)
      (c.gY * (z t).2.2.1 x) (pos z x t)) t := by
  have hd := ((solves_iff _ _ _ _).mp hz).1.1 t x
  dsimp only at hd
  conv at hd => arg 2; rw [← hp t]
  simp only [project,hm,hr,sheet_matter,neg_mul,Real.sin_neg,neg_neg] at hd
  exact project_deriv hd

end SeedCore.V5.Counterflow

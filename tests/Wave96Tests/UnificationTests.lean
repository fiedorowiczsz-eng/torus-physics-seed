import SeedCore.V5.Unification.B1Unification_probe
import Mathlib.Analysis.Real.Pi.Bounds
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

namespace SeedCore.V5.Tests

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset SeedCore.V5.Synthesis SeedCore.V5.PullGrid
open SeedCore.L5_DiracMaxwellTwoSpecies
open Filter hiding pi join
open Topology
open Real (pi)

def tilted : SeedPair := (3/5,4/5 * Complex.I)
theorem normal : normSq tilted = 1 := by norm_num [tilted,normSq,norm_mul]

def heavy : Couplings := ⟨7/3,-5/2,0,3,-1,by norm_num⟩
theorem heavy_minimal : vacuum heavy := Or.inr (by norm_num [heavy])

theorem heavy_pair (b : Mode) : CommonHamiltonian normal box_even heavy b (-2) :=
  initial_data_unification.common box _ normal box_even heavy b _ rfl heavy_minimal (by norm_num)

theorem tilted_exact (b : Mode) : ∃! w, Driven normal box_even specimen b 1 w ∧
    CapMatch tilted 1 specimen w := by
  have hc := initial_data_unification.common box _ normal box_even specimen b 1 rfl
    (Or.inr (by norm_num [specimen,PairN.params])) one_ne_zero
  obtain ⟨w,hw,hu⟩ := hc.excitation
  have hb : 8*(1:ℝ)^2 ≤ pi^2 := by nlinarith [Real.pi_gt_three]
  exact ⟨w,⟨hw,hw.2.2.2.2.2.2.2 rfl rfl hb⟩,fun y h => hu y h.1⟩

theorem crossing (b : Mode) :
    ∃ (v : ℝ) (w : ℝ → World box Four), Realized normal box_even heavy b (-2) v w ∧
      field (w 0) = 0 ∧ field (w (pi/4)) = -10000*pi ∧
      Outside (-2) (w (pi/4)).1.2.1 ∧ currentR (quartet heavy b (-2)) (w 0).1 2 0 = 4 ∧
      (∀ t, particles (quartet heavy b (-2)) (w t) = 36) := by
  obtain ⟨v,_,w,⟨hw,he,ho,_⟩,_⟩ := (heavy_pair b).target (-10000*pi)
  refine ⟨v,w,hw,hw.initial_field,he,ho ?_,?_,?_⟩
  · rw [abs_of_pos (by nlinarith [Real.pi_pos])]
    linarith [Real.pi_pos]
  · rw [hw.initial_current]; norm_num
  · intro t
    rw [hw.population,box_degree]; norm_num

theorem same_hamiltonian_any_sign (b : Mode) :
    ∃! w, Driven normal box_even heavy b (-2) w := (heavy_pair b).excitation

theorem any_threshold (M : ℝ) :
    ∃ v, ∃! w, Injected normal box_even heavy .scalar (-2) M v w :=
  (heavy_pair .scalar).large M

theorem fixed_tests_suffice {z : ℝ → World box Four} (b : Mode)
    (hu : valid (z (-5))) (hs : LockU.Fixed (z (-5))) :
    Motion (quartet heavy b (-2)) z ↔ QuartetForm.RestrictedPath (quartet heavy b (-2)) z :=
  (initial_data_unification.sector box).variations heavy b (-2) z (-5) hu hs

theorem alternating_run (N : ℕ) (M : ℝ) :
    let v := sufficient heavy.r (-2) M N
    ∃! w, Programmed normal box_even heavy .scalar (-2) M N v w ∧ Visits (-2) M N w :=
  (heavy_pair .scalar).explicit M N _ le_rfl

theorem reversed_without_retuning (b : Mode) :
    ∃ w, Realized normal box_even specimen b (pi/4) 80 w ∧
      ∀ T : ℝ, |T| ≤ 17 → ∃ t ∈ Set.Icc (5*pi/12) (7*pi/12), field (w t) = T := by
  obtain ⟨w,⟨hw,_,_,ht⟩,_⟩ := initial_data_unification.preset tilted normal b
  exact ⟨w,hw.full,ht⟩

theorem constraints_from_one_time (b : Mode) (v : ℝ) (z : ℝ → World box Four)
    (hi : z 0 = put normal heavy b (-2) (start box_even v))
    (hm : Motion (quartet heavy b (-2)) z) :
    (∀ t, Law (quartet heavy b (-2)) (z t)) ∧ ∀ t, (z t).1.1.2 = fun _ => fromSeed tilted := by
  have hz := ((heavy_pair b).initial v z).mpr ⟨hi,hm⟩
  obtain ⟨r,_,_,hr⟩ := hz.reduction
  exact ⟨hz.law,fun t => (hr t).1.higgs⟩

theorem arbitrary_velocity_gauge (K : ℝ → Scalar box) (p : ℝ → Sites box → ℝ)
    (hk : Continuous K) (hp : Continuous p) (s : World box Four) (hs : valid s)
    (hg : Law (quartet heavy .chiral (-2)) s) :
    ∃! z, FrameCertificate (quartet heavy .chiral (-2)) K p s (-7) z ∧
      ∀ t, Law (quartet heavy .chiral (-2)) (z t) ∧
        withPotential (quartet heavy .chiral (-2)) (K t) (p t) (z t) =
          energy (quartet heavy .chiral (-2)) s := by
  obtain ⟨z,hz,h⟩ := (heavy_pair .chiral).full.temporal K p hk hp s hs (-7)
  exact ⟨z,⟨hz,fun t => ⟨(hz.propagate t).mpr hg,hz.constrained hg t⟩⟩,fun y hy => h y hy.1⟩

theorem all_lifts_cost (c : Couplings) (s : LieA.Space (fun _ => 2))
    (h : s.1.1.1 = 0) : Geometry.costs c 1 s = Set.Ici (3 * Real.pi^2) := by
  rw [(initial_data_unification.geometry (fun _ => 2)).costs
    (by decide) (by decide) 1 one_ne_zero c s h]
  congr 1
  norm_num
  ring

theorem three_responses (b : Mode) :
    Response.YukawaResponses ⟨0,0,1,1,1,by norm_num⟩ b 1 :=
  (initial_data_unification.sector twoSites).responses _ b 1 rfl rfl
    (by norm_num) (by norm_num) (by norm_num) one_ne_zero

end SeedCore.V5.Tests

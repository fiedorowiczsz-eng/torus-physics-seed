import SeedCore.V5.Sector.JetBound
import SeedCore.V5.Sector.OnsetComplete
import SeedCore.V5.Sector.OnsetOrders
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

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.JetFinite SeedCore.V5.LightU SeedCore.V5.Slab

def samples (c : Couplings) (b : Mode) (q : ℝ) (z : ℝ → RState) (x : Site) :
    ℕ → ℝ → ℝ
  | 0 => excess z x
  | k+1 => fun t => ((along (system c b q))^[k] (momentum x)) (z t)

variable {c : Couplings} {b : Mode} {q : ℝ} {z : ℝ → RState}

theorem sample_rates (hz : Solves c b q z) (x : Site) (i : ℕ) (t : ℝ) :
    HasDerivAt (samples c b q z x i) (samples c b q z x (i+1) t) t := by
  cases i with
  | zero =>
    exact (((solves_iff _ _ _ _).mp hz).2.1 t x).sub_const 1
  | succ i =>
    have hd := closed (n := twoSites) c b q
    rw [samples,samples,Function.iterate_succ_apply']
    exact hasDerivAt_along (hd _ (hd.iterate_mem (generated_pi q x) i)).1 (hz t)

/-- Order five of the Higgs momentum really is needed. The assertion
here is an identity of state functions at launch, with no orbit input. -/
theorem launch_jets (c : Couplings) (b : Mode) (q : ℝ)
    (hm : c.m = 0) (hr : c.r = 0) (hv : vacuum c) :
    Passes c b q 4 launch ∧
    ∀ x : Site, ((along (system c b q))^[5] (momentum x)) launch =
      48 * c.gY^2 * q^2 * occupied x := by
  obtain ⟨z,⟨hi,hz⟩,_⟩ := radial_global c b q launch 0
  have he (x : Site) := tower_at_zero (sample_rates hz x) (n := 6)
    (a := c.gY^2*q^2*occupied x/15) (delayed hm hr hv hz hi x)
  constructor
  · intro x k h
    rw [← hi]
    exact (he x).1 (k+1) (by omega)
  · intro x
    have hh := (he x).2
    change ((along (system c b q))^[5] (momentum x)) (z 0) = _ at hh
    rw [hi] at hh
    rw [hh]
    norm_num [Nat.factorial]
    ring

/-- Criterion on the entire non-Abelian flow. A test of lower order
cannot certify freezing, even restricted to neutral, physical data. -/
theorem obstruction_low_order (c : Couplings) (b : Mode) (q : ℝ)
    (hm : c.m = 0) (hr : c.r = 0) (hv : vacuum c) (hy : c.gY ≠ 0) (hq : q ≠ 0) :
    Law (quartet c b q) (toWorld launch) ∧ Passes c b q 4 launch ∧
      ¬ Passes c b q 5 launch ∧
      ∀ y : ℝ → World twoSites Four, Motion (quartet c b q) y → y 0 = toWorld launch →
        ¬ (∀ t, (y t).1.1.2 = radialField launch.2.2.1 ∧ (y t).2.1.2 = 0) := by
  obtain ⟨h₄,he⟩ := launch_jets c b q hm hr hv
  have hx : ¬ Passes c b q 5 launch := by
    intro h
    have ht := h 0 5 le_rfl
    rw [he,show occupied 0 = 1 by simp [occupied]] at ht
    exact (by positivity : 0 < 48*c.gY^2*q^2*1).ne' ht
  refine ⟨initial_law c b q,h₄,hx,?_⟩
  intro y h hi hf
  obtain ⟨hz,hs⟩ := locked_solution h hi
  have h₀ := (world_constant h hi).mp hf
  apply hx
  intro x k _
  rw [← hs]
  exact (closed c b q).iterate_zero (generated_pi q x) hz (fun t => h₀ t x) k 0

end SeedCore.V5.Polynomial

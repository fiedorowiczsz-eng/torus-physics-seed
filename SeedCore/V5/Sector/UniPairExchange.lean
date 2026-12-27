import SeedCore.V5.Sector.UniPairBalance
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

/-- The nonzero local Yukawa expectations agree, even when both change. -/
theorem moment_reading (b : Mode) (s : RState) (hs : project s = s) (x : Site) :
    moment b (s.1.1 x) = massX b (spinProjection s.1.1 x) ∧
    diracDensity (s.1.1 x) = normSq (spinProjection s.1.1 x) := by
  rw [← hs]
  refine ⟨expectation _ _,?_⟩
  simp [project,diracDensity,spinProjection,up,plus,normSq]

theorem populated (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (hp : ∀ t, project (z t) = z t)
    {F W : ℝ} (hi : z 0 = prepared F W) (x : Site) (t : ℝ) :
    diracDensity ((z t).1.1 x) = 6 := by
  have hd (s : ℝ) := (intensity (spin_rate hm hr hz hp x s)).2
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [(moment_reading b _ (hp t) x).2]
  exact he.trans ((show pos z x 0 = startSpin by rw [pos,hi]; rfl).symm ▸
    (initial_values b).1)

theorem exchange (hm : c.m = 0) (hr : c.r = 0)
    (hz : Solves c b q z) (hp : ∀ t, project (z t) = z t)
    {W : ℝ} (hi : z 0 = prepared 0 W) :
    Jet (fun s => moment b ((z s).1.1 0) - 4) 2
      (-2 * q * W * (if b = .scalar then 4 else -4)) := by
  have hh (t : ℝ) := observables (spin_rate hm hr hz hp 0 t)
  have he : pos z 0 0 = startSpin := by rw [pos,hi]; rfl
  have ha : HasDerivAt (fun t => q * potential z 0 t) (q * (2 * W)) 0 := by
    refine ((((solves_iff _ _ _ _).mp hz).1.2.2.1 0 2 0).const_mul q).congr_deriv ?_
    simp [hi,prepared,sheet,pulse,occupied]
  have h₀ : q * potential z 0 0 = 0 := by simp [Onset.potential,hi,prepared,sheet,pulse]
  have hs : Jet (angle q z 0) 1 (q * (2 * W)) :=
    (Jet.of_first ha h₀).sin ha.continuousAt h₀
  have hc : ContinuousAt (fun t => massY b (pos z 0 t)) 0 := (hh 0).2.continuousAt
  have h := ((hs.scale (-2)).multiply hc).integrate
    (f := fun t => massX b (pos z 0 t) - 4)
    (fun t => (hh t).1.sub_const 4) (by rw [he,(initial_values b).2.2.1,sub_self])
  rw [he,(initial_values b).2.2.2] at h
  convert h.congr (g := fun s => moment b ((z s).1.1 0) - 4)
    (fun s => by rw [(moment_reading b _ (hp s) 0).1]; rfl) using 1
  cases b <;> norm_num <;> ring

end SeedCore.V5.Counterflow

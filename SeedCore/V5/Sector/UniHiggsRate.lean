import SeedCore.V5.Sector.JetMeasured
import SeedCore.V5.Sector.RadialURate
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

open SeedCore.V5.Polynomial (Dg Rg scalar closed speed_matter generated generated_spin)
open SeedCore.V5.JetFinite (along)

def rate (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) (s : RadialState n) :=
  sourceRate c b q s.1.1 s.1.2 s.2.1.1 s.2.2.1 x

theorem rate_smooth (c : Couplings) (b : Mode) (q : ℝ) (x : Sites n) :
    ContDiff ℝ 1 (rate c b q x) := by
  let A := generated (n := n) q
  have hw (v w : RadialState n → DiracSpinor) (hv : Dg A v) (hw : Dg A w) :
      Rg A (fun s => momentRate b (v s) (w s)) :=
    ((hw.inner (hv.mass b)).add (hv.inner (hw.mass b))).1
  apply (closed c b q (rate c b q x) _).1
  exact (scalar A c.gY).mul ((hw _ _ (generated_spin q false x)
    (speed_matter c b q false x)).sub
    (hw _ _ (generated_spin q true x) (speed_matter c b q true x)))

def tangent (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) (t : ℝ) :=
  s + t • system c b q s

theorem tangent_at (c : Couplings) (b : Mode) (q : ℝ) (s : RadialState n) :
    HasDerivAt (tangent c b q s) (system c b q s) 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const
    (system c b q s)).const_add s)

/-- Equality of directional derivatives at the launch point suffices.
    No assumption about spatial uniformity at later times. -/
theorem along_tangent {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {y z : ℝ → X} {v : X} {a : ℝ}
    (hf : ContDiff ℝ 1 f) (hy : HasDerivAt y v 0) (hz : HasDerivAt z v 0) (he : y 0 = z 0)
    (h : HasDerivAt (f ∘ y) a 0) : HasDerivAt (f ∘ z) a 0 := by
  have hu := (hf.differentiable (by norm_num) (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy
  have hv := (hf.differentiable (by norm_num) (z 0)).hasFDerivAt.comp_hasDerivAt 0 hz
  have e := hu.unique h
  rw [he] at e
  exact hv.congr_deriv e

theorem rate_deriv {z : ℝ → RadialState n} (hz : Solves c b q z) {s : RadialState n}
    (hi : z 0 = s) (x : Sites n) {a : ℝ}
    (h : HasDerivAt (rate c b q x ∘ tangent c b q s) a 0) :
    HasDerivAt (rate c b q x ∘ z) a 0 := by
  subst s
  exact along_tangent (rate_smooth c b q x) (tangent_at c b q (z 0)) (hz 0)
    (by simp [tangent]) h

end SeedCore.V5.Response

import SeedCore.V5.Unification.UniGroup
import SeedCore.V5.Unification.GaugeUMotion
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

open SeedCore.V5.GaugeU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)

def reframe (s : Physical n ι) : Physical n ι :=
  ⟨transform d g h s.val,valid_transform d g h s.property⟩

omit [Fintype ι] in
theorem reframe_cancel (s : Physical n ι) : reframe d g.dagger (-h) (reframe d g h s) = s :=
  Subtype.ext (transform_inverse d g h s.val)

omit [Fintype ι] in
theorem reframe_comp (k : Gauge n) (l : Sites n → ℝ) (s : Physical n ι) :
    reframe d g h (reframe d k l s) = reframe d (gComp g k) (h+l) s :=
  Subtype.ext (transform_comp d g k h l s.val)

theorem reframe_continuous : Continuous (reframe d g h) :=
  ((continuous_iff_continuousAt.mpr fun s =>
    (transform_hasFDerivAt d g h s).continuousAt).comp continuous_subtypeVal).subtype_mk _

def gaugeMap : Physical n ι ≃ₜ Physical n ι where
  toFun := reframe d g h
  invFun := reframe d g.dagger (-h)
  left_inv := reframe_cancel d g h
  right_inv := fun s => Subtype.ext (transform_inverse_right d g h s.val)
  continuous_toFun := reframe_continuous d g h
  continuous_invFun := reframe_continuous d g.dagger (-h)

/-- Commutation with the nonlinear all-time solution operator. -/
theorem advance_covariant (t : ℝ) (s : Physical n ι) :
    advance d t (reframe d g h s) = reframe d g h (advance d t s) := by
  have h₀ : transform d g h (solution d s 0) = (reframe d g h s).val :=
    congrArg (transform d g h) (solution_spec d s).start
  have hm := motion_covariant d (vEnergy_smooth d) g h (solution_spec d s).evolves
  exact Subtype.ext ((congrFun ((solution_spec d (reframe d g h s)).unique _ h₀ hm) t).symm)

theorem gauge_time_commute (t : ℝ) : Function.Commute (timeMap (n := n) d t) (gaugeMap d g h) :=
  advance_covariant d g h t

theorem gauge_certified {s : World n ι} {z : ℝ → World n ι} {t₀ : ℝ}
    (hc : Certified d s t₀ z) : Certified d (transform d g h s) t₀ (transform d g h ∘ z) :=
  certify (congrArg (transform d g h) hc.start)
    (motion_covariant d (vEnergy_smooth d) g h hc.evolves)
    (fun t => valid_transform d g h (hc.valid_all t))

theorem gauge_local (z : ℝ → World n ι) :
    LocalSystem d (transform d g h ∘ z) ↔ LocalSystem d z := by
  rw [local_equations,local_equations]
  exact motion_iff d (vEnergy_smooth d) g h z

theorem gauge_path (z : ℝ → World n ι) :
    HamiltonPath d (transform d g h ∘ z) ↔ HamiltonPath d z := by
  simp only [canonical_path,Function.comp_def,valid_iff,motion_iff d (vEnergy_smooth d)]

end SeedCore.V5.Product

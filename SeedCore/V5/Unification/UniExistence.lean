import SeedCore.V5.Unification.UniTrajectories
import SeedCore.V5.Unification.GrowthUCauchy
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- All analytic estimates and differential identities have been
discharged for the very same Hamiltonian. No condition on the flux,
the charges, the radial velocity or the initial Gauss values. -/
theorem cauchy (d : Model ι) (s : World n ι) (hs : valid s) (t₀ : ℝ) :
    ∃! z : ℝ → World n ι, z t₀ = s ∧ Motion d z :=
  GrowthU.global_Cauchy_at d (speed_smooth d) (scaled_energy d) (number_rate d) t₀ s hs

theorem certified_cauchy (d : Model ι) (s : World n ι) (hs : valid s) (t₀ : ℝ) :
    ∃! z, Certified d s t₀ z := by
  obtain ⟨z,⟨he,hz⟩,hu⟩ := cauchy d s hs t₀
  refine ⟨z,certify he hz (GrowthU.motion_valid hz (u := t₀) (he.symm ▸ hs)),?_⟩
  exact fun y hy => hu y ⟨hy.start,hy.evolves⟩

theorem unique_local_system (d : Model ι) (s : World n ι) (hs : valid s) (t₀ : ℝ) :
    ∃! z, z t₀ = s ∧ LocalSystem d z := by
  simp only [local_equations]
  exact cauchy d s hs t₀

theorem unique_Hamilton_path (d : Model ι) (s : World n ι) (hs : valid s) (t₀ : ℝ) :
    ∃! z, z t₀ = s ∧ HamiltonPath d z := by
  obtain ⟨z,h,_⟩ := certified_cauchy d s hs t₀
  exact ⟨z,⟨h.start,h.variational⟩,fun y hy =>
    h.unique y hy.1 ((canonical_path d y).mp hy.2).2⟩

abbrev Physical (n : Fin 3 → ℕ) (ι : Type) := {s : World n ι // valid s}

def solution (d : Model ι) (s : Physical n ι) : ℝ → World n ι :=
  (certified_cauchy d s.val s.property 0).exists.choose

theorem solution_spec (d : Model ι) (s : Physical n ι) :
    Certified d s.val 0 (solution d s) :=
  (certified_cauchy d s.val s.property 0).exists.choose_spec

def advance (d : Model ι) (t : ℝ) (s : Physical n ι) : Physical n ι :=
  ⟨solution d s t,(solution_spec d s).valid_all t⟩

theorem advance_zero (d : Model ι) (s : Physical n ι) :
    advance d 0 s = s := Subtype.ext (solution_spec d s).start

theorem advance_add (d : Model ι) (t u : ℝ) (s : Physical n ι) :
    advance d (t+u) s = advance d t (advance d u s) := by
  have he := (solution_spec d (advance d u s)).unique _ (by simp [advance])
    ((solution_spec d s).evolves.translate u)
  exact Subtype.ext (congrFun he t)

theorem advance_cancel (d : Model ι) (t : ℝ) (s : Physical n ι) :
    advance d (-t) (advance d t s) = s := by
  rw [← advance_add,neg_add_cancel,advance_zero]

theorem law_transport (d : Model ι) (t : ℝ) (s : Physical n ι) :
    Law d (advance d t s).val ↔ Law d s.val := (solution_spec d s).propagate t

end SeedCore.V5.Product

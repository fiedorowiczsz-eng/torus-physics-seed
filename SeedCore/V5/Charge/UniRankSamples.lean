import SeedCore.V5.Charge.ChargeCLinkTest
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
open SeedCore.V5.B1YM hiding flux
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

end SeedCore.V5.Product

namespace SeedCore.V5.Recovery

open SeedCore.V5.Product SeedCore.V5.ChargeC
open SeedCore.L5_DiracMaxwellTwoSpecies
open Real (pi)
open Filter hiding pi join
open Topology

/-- Evaluation on a set of size bounded by the dimension suffices for
all linear observables in a family, even if its parameter set is infinite. -/
theorem finite_samples {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : ℝ → (V →ₗ[ℝ] ℝ)) :
    ∃ B : Finset ℝ, B.card ≤ Module.finrank ℝ V ∧
      ∀ v, (∀ a ∈ B, f a v = 0) → ∀ a, f a v = 0 := by
  classical
  obtain ⟨b,hb,hb',_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range f)
  choose g hg using hb
  refine ⟨Finset.univ.image g,?_,?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ,Fintype.card_fin]
    exact (Submodule.span ℝ (Set.range f)).finrank_le.trans_eq
      (Module.finrank_linearMap_self ℝ ℝ V)
  · intro v hv a
    have hh : f a ∈ Submodule.span ℝ (Set.range b) := by
      rw [hb']
      exact Submodule.subset_span (Set.mem_range_self _)
    generalize f a = y at hh ⊢
    induction hh using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      rw [← hg]
      exact hv _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    | zero => rfl
    | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
    | smul _ _ _ h => simp [h]

abbrev Amplitudes (ι : Type) := (ι → ℂ) × ℂ

variable {ι : Type} [Fintype ι]

theorem samples_card :
    Module.finrank ℝ (Amplitudes ι) = 2 * (Fintype.card ι + 1) := by
  unfold Amplitudes
  rw [Module.finrank_prod,Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]
  ring

end SeedCore.V5.Recovery

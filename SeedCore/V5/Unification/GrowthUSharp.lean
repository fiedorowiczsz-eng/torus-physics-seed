import SeedCore.V5.Unification.GrowthUCoercive
import SeedCore.V5.Unification.GrowthUDrift

/-!
Sharpness of the hypothesis on λ.  At λ = 0 a uniform free Higgs
trajectory exists at fixed particle number and energy, with A = E = 0.
The two Gauss constraints do not repair the lack of coercivity.
-/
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
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius

namespace SeedCore.V5.GrowthU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def freeHiggs (n : Fin 3 → ℕ) (ι : Type) (K : Color) (t : ℝ) : World n ι :=
  vacuumLift (Homogeneous.state n K t 1) 0 0

theorem freeHiggs_motion (d : Model ι) (hl : d.c.lam = 0) (K : Color) :
    Motion d (freeHiggs n ι K) := by
  unfold freeHiggs
  simpa only [mul_zero,sub_zero] using
    lift_motion d (Homogeneous.free (n := n) d.c hl K) (fun _ => rfl) 0 0

theorem freeHiggs_invariants (d : Model ι) (hl : d.c.lam = 0) (K : Color) (t : ℝ) :
    valid (freeHiggs n ι K t) ∧ Law d (freeHiggs n ι K t) ∧
    particles d (freeHiggs n ι K t) = 0 ∧
    energy d (freeHiggs n ι K t) = energy d (freeHiggs n ι K 0) := by
  refine ⟨lift_valid (Homogeneous.physical n K t 1) 0 0,
    lift_law d (Homogeneous.law K t 1) rfl 0 0, lift_particles d _ _ _,?_⟩
  simp [energy,freeHiggs,vacuumLift,Homogeneous.state,empty_potential,bosonic,spatial,
    covariantDiff,trPair,quartic,hl]

omit [Fintype ι] in
theorem freeHiggs_escape (K : Color) (hK : K ≠ 0) (R : ℝ) :
    ∃ t, R < ‖(freeHiggs n ι K t).1.1.2‖ := by
  let t := (R+1) / ‖K‖
  have he : t * ‖K‖ = R+1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hK)
  have ht : R < ‖t • K‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact lt_of_lt_of_le ((lt_add_one R).trans_eq he.symm)
      (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _))
  exact ⟨t,ht.trans_le (norm_le_pi_norm (freeHiggs n ι K t).1.1.2 (0 : Sites n))⟩

private theorem axis_ne : fromSeed (1,0) ≠ 0 := by
  intro h
  have he := congrArg (fun K : Color => K.val 0 0) h
  simp [fromSeed,blochHiggs_explicit] at he

/-- An exact criterion on the model, for each fixed grid. -/
theorem higgs_levels_iff (d : Model ι) :
    (∀ N H : ℝ, ∃ R : ℝ, ∀ s : World n ι, valid s → Law d s →
      particles d s = N → energy d s = H → ‖s.1.1.2‖ ≤ R) ↔ 0 < d.c.lam := by
  constructor
  · intro h
    by_contra hn
    have hl := le_antisymm (not_lt.mp hn) d.c.lam_nonneg
    let K := fromSeed (1,0)
    obtain ⟨R,hR⟩ := h 0 (energy d (freeHiggs n ι K 0))
    obtain ⟨t,ht⟩ := freeHiggs_escape (n := n) (ι := ι) K axis_ne R
    obtain ⟨hv,hg,hp,he⟩ := freeHiggs_invariants (n := n) d hl K t
    exact ht.not_ge (hR _ hv hg hp he)
  · intro hl N H
    obtain ⟨R,_,h⟩ := bounded_energy_level (n := n) d hl N H
    exact ⟨R,fun s hu _ hn he => (h s hu hn he).higgs⟩

end SeedCore.V5.GrowthU

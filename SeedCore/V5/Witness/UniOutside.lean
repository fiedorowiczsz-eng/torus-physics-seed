import SeedCore.V5.Unification.UniData
import SeedCore.V5.YangMills.B1RestrictCapEnergy
import SeedCore.V5.YangMills.B1RestrictWilson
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

open SeedCore.V5.B1Restrict
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ}

/-- The two disagreements are about gradients on the whole array. A
pointwise face mismatch alone would not exclude cancellation by coDiv. -/
structure Outside (q : ℝ) (A : LinkArray n) : Prop where
  wilson_force : wilsonMagnetic q A ≠ magnetic A
  capped_force : capMagnetic q A ≠ magnetic A
  wilson_energy : ∀ u, normSq u = 1 → wilsonEnergy q (embed u q A) ≠ emEnergy A 0
  capped_energy : ∀ u, normSq u = 1 → capEnergy q (embed u q A) ≠ emEnergy A 0

theorem outside_iff (hq : q ≠ 0) (A : LinkArray n) :
    Outside q A ↔ ∃ i j x, pi/2 < |q * flux A i j x| := by
  constructor
  · intro h
    have hh := mt (capMagnetic_iff hq A).mpr h.capped_force
    unfold halfBranch at hh
    push Not at hh
    exact hh
  · rintro ⟨i,j,x,hh⟩
    have hc : ¬halfBranch q A := fun h => (h i j x).not_gt hh
    have hw : flux A ≠ 0 := by
      intro h
      rw [h] at hh
      simp only [Pi.zero_apply,mul_zero,abs_zero] at hh
      exact (by positivity : 0 < pi/2).asymm hh
    exact ⟨mt (wilsonMagnetic_eq_iff hq A).mp hw,
      mt (capMagnetic_iff hq A).mp hc,fun _ hu => mt (wilsonEnergy_eq_iff hu hq A).mp hw,
      fun _ hu => mt (capEnergy_iff hu hq A).mp hc⟩

theorem above_full_turn {A : LinkArray n} {i j : Fin 3} {x : Sites n}
    (h : 2*pi < |q * flux A i j x|) : Outside q A := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp only [zero_mul,abs_zero] at h
    exact (by positivity : 0 < 2*pi).asymm h
  exact (outside_iff hq A).mpr ⟨i,j,x,by linarith [Real.pi_pos]⟩

end SeedCore.V5.Product

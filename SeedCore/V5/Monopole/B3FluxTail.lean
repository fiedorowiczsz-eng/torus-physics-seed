import SeedCore.V5.Monopole.B3FluxGeneral

/-!
# Ilościowa kontrola na skończonym promieniu

Po zidentyfikowaniu sektora błąd strumienia jest ograniczony przez pozostałą
na zewnątrz energię ze stałą jeden. Dla monopola ograniczenie jest osiągane.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real

/-- Skończona energia wystarcza do kontroli przez ogon, bez dodatkowych stałych.
Do słuszności oszacowania nie jest potrzebna granica modułu Higgsa. -/
theorem spatialFlux_error_le_tail {p : SpatialFields} {q R : ℝ} (hs : FluxSector q p)
    (hR : 0 ≤ R) :
    |spatialFlux p R - q| ≤ spatialEnergy p - ∫ x in Metric.ball (0 : Space) R, spatialMass p x := by
  let S := Metric.ball (0 : Space) R
  have hd := spatialDefect_integrable hs.regular hs.finite
  have hlo := setIntegral_le_integral (s := S) hd
    (Eventually.of_forall (spatialDefect_nonneg p))
  have hi : Integrable (fun x => 2 * spatialMass p x - spatialDefect p x) :=
    (hs.finite.const_mul 2).sub hd
  have hup := setIntegral_le_integral (s := S) hi
    (Eventually.of_forall fun x => sub_nonneg.mpr (spatialDefect_le p x))
  rw [integral_sub (hs.finite.const_mul 2).integrableOn hd.integrableOn,
    integral_sub (hs.finite.const_mul 2) hd, integral_const_mul, integral_const_mul] at hup
  have hgap := spatial_energy_gap hs
  have hball := spatial_ball_identity hs.regular hR
  unfold S at hlo hup
  unfold spatialEnergy at hgap ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pole spełniające równania Bogomolnego wysyca ograniczenie ogonowe na każdej kuli. -/
theorem spatialFlux_error_eq_tail_of_bps {p : SpatialFields} {q R : ℝ} (hs : FluxSector q p)
    (hR : 0 ≤ R)
    (hb : ∀ i : Fin 3, ∀ x : Space, spatialMagnetic p i x = spatialGradient p i x) :
    |spatialFlux p R - q| = spatialEnergy p - ∫ x in Metric.ball (0 : Space) R, spatialMass p x := by
  have hz : spatialDefect p = 0 := by
    funext x
    exact (spatialDefect_eq_zero_iff p x).mpr (fun i => hb i x)
  have he := spatial_ball_identity hs.regular hR
  simp only [hz, Pi.zero_apply, integral_zero, add_zero] at he
  have hle := setIntegral_le_integral (s := Metric.ball (0 : Space) R) hs.finite
    (Eventually.of_forall (spatialMass_nonnegative p))
  change _ ≤ spatialEnergy p at hle
  rw [he, (spatial_energy_eq_iff hs).mpr hb] at hle ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

end SeedCore.V5.B3Flux

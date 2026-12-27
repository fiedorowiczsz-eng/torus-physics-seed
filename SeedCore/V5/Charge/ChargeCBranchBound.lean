import SeedCore.V5.Charge.ChargeCTangent

/-!
# Krotność ładunku dla mapy różniczkowalnej w zerze

Wystarczy zgodność z fazą, oboma źródłami Gaussa i próżnią na czystej
gałęzi. Nie ma warunku zachowania liczby, izometrii, injektywności
ani zespolonej liniowości mapy wejściowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product

variable {ι : Type} [Fintype ι] {s : ℝ} {d : Model ι}
variable {F : DiracSpinor → ι → IsoSpinor}

theorem axis_sum_zero {X : ι → IsoSpinor} (h : (∑ i, (charge (X i)).val) = 0)
    (u : SeedPair) : (∑ i, jrChargeDensity u 1 (X i)) = 0 := by
  simp only [← charge_seed,one_mul,trPair,← Finset.sum_div,← Complex.re_sum,
    ← Matrix.trace_sum,← Finset.sum_mul,h,Matrix.zero_mul,Matrix.trace_zero,
    Complex.zero_re,zero_div]

theorem tangent_colour (h0 : F 0 = 0) (hd : DifferentiableAt ℝ F 0)
    (hc : ∀ p, (∑ i, (charge (F p i)).val) = 0) (p : DiracSpinor) (u : SeedPair) :
    (∑ i, jrChargeDensity u 1 (tangentBranch F i p)) = 0 := by
  let V (X : ι → IsoSpinor) : ℝ := ∑ i, jrChargeDensity u 1 (X i)
  have hv : Continuous V := by
    simp only [V,real_colour]
    fun_prop
  have hs (t : ℝ) (X : ι → IsoSpinor) : V (t • X) = t^2 * V X := by
    simp only [V,Pi.smul_apply,colour_square,Finset.mul_sum]
  have he (v : DiracSpinor) : V (F v) = 0 * diracDensity v := by
    rw [zero_mul]
    exact axis_sum_zero (hc v) u
  exact (tangent_quadratic h0 hd V hv hs he p).trans (zero_mul _)

theorem tangent_density (h0 : F 0 = 0) (hd : DifferentiableAt ℝ F 0)
    (he : ∀ p, d.weight * ∑ i, d.Q i * jrDensity (F p i) = s * diracDensity p)
    (p : DiracSpinor) :
    d.weight * ∑ i, d.Q i * jrDensity (tangentBranch F i p) = s * diracDensity p := by
  let V (X : ι → IsoSpinor) := d.weight * ∑ i, d.Q i * jrDensity (X i)
  have hv : Continuous V := by
    simp only [V,real_density]
    fun_prop
  have hs (t : ℝ) (X : ι → IsoSpinor) : V (t • X) = t^2 * V X := by
    simp only [V,Pi.smul_apply,density_square,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact tangent_quadratic h0 hd V hv hs he p

theorem differentiable_multiplicity (hs : s ≠ 0) (h0 : F 0 = 0)
    (hd : DifferentiableAt ℝ F 0)
    (hφ : ∀ t p i, F (phase s t • p) i = phase (d.Q i) t • F p i)
    (hc : ∀ p, (∑ i, (charge (F p i)).val) = 0)
    (he : ∀ p, d.weight * ∑ i, d.Q i * jrDensity (F p i) = s * diracDensity p) :
    ∃ i j, i ≠ j ∧ d.Q i = s ∧ d.Q j = s :=
  real_multiplicity (L := tangentBranch F) hs (tangent_phase h0 hd hφ)
    (fun p u _ => tangent_colour h0 hd hc p u) (tangent_density h0 hd he)

end SeedCore.V5.ChargeC

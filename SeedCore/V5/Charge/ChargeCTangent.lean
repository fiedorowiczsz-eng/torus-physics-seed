import SeedCore.V5.Charge.ChargeCRealBound
import SeedCore.V5.Charge.ChargeCCopies

/-!
# Przejście do różniczki podniesienia w próżni

Nie zakładamy liniowości mapy wejściowej. Wystarczy rzeczywista
różniczkowalność przy zerze, wysyłanie zera w zero i odpowiednie
tożsamości na całej gałęzi. Zarówno cechowanie, jak i kwadratowe
gęstości przechodzą na różniczkę rzeczywistą.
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
open Filter Topology

variable {ι : Type} [Fintype ι] {F : DiracSpinor → ι → IsoSpinor}
variable {d : Model ι} {s : ℝ}

/-- Iloraz kierunkowy przy zerze dla całej rodziny smaków. -/
theorem vacuum_limit (h0 : F 0 = 0) (hd : DifferentiableAt ℝ F 0) (p : DiracSpinor) :
    Tendsto (fun t : ℝ => t⁻¹ • F (t • p)) (𝓝[≠] 0) (𝓝 (fderiv ℝ F 0 p)) := by
  have hp : HasDerivAt (fun t : ℝ => t • p) p 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const p
  have he : HasDerivAt (fun t : ℝ => F (t • p)) (fderiv ℝ F 0 p) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (zero_smul ℝ p).symm
  rw [hasDerivAt_iff_tendsto_slope_zero] at he
  simpa only [zero_add,zero_smul,h0,sub_zero] using he

def tangentBranch (F : DiracSpinor → ι → IsoSpinor) (i : ι) : RealFibre :=
  (LinearMap.proj i).comp (fderiv ℝ F 0).toLinearMap

theorem tangent_phase (h0 : F 0 = 0) (hd : DifferentiableAt ℝ F 0)
    (h : ∀ t p i, F (phase s t • p) i = phase (d.Q i) t • F p i) (i : ι) :
    IntertwinesPhase s (d.Q i) (tangentBranch F i) := by
  intro t p
  have hv (v : DiracSpinor) := tendsto_pi_nhds.mp (vacuum_limit h0 hd v) i
  have h₁ := hv (phase s t • p)
  have h₂ := (hv p).const_smul (phase (d.Q i) t)
  apply tendsto_nhds_unique h₁
  refine h₂.congr' (Eventually.of_forall fun r => ?_)
  simp only [Pi.smul_apply,smul_comm r (phase s t),h,smul_comm r⁻¹ (phase (d.Q i) t)]

/-- Wersja dla dowolnej ciągłej obserwabli jednorodnej stopnia drugiego. -/
theorem tangent_quadratic (h0 : F 0 = 0) (hd : DifferentiableAt ℝ F 0)
    (V : (ι → IsoSpinor) → ℝ) (hv : Continuous V)
    (hs : ∀ (t : ℝ) X, V (t • X) = t^2 * V X)
    (he : ∀ p, V (F p) = s * diracDensity p) (p : DiracSpinor) :
    V (fderiv ℝ F 0 p) = s * diracDensity p := by
  have ht := (hv.tendsto _).comp (vacuum_limit h0 hd p)
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (hne : t ≠ 0)
  rw [Function.comp_apply,hs,he,← Complex.coe_smul,scaled_spin_density]
  field_simp

theorem real_density (X : IsoSpinor) : jrDensity X = jrReal X X := by
  change _ = (jrInner X X).re
  rw [jrInner_self,Complex.ofReal_re]

theorem real_colour (u : SeedPair) (X : IsoSpinor) :
    jrChargeDensity u 1 X = -jrReal X (isoTensor (blochHiggs u) X) := by
  rw [jrChargeDensity,neg_one_mul]
  rfl

theorem density_square (t : ℝ) (X : IsoSpinor) : jrDensity (t • X) = t^2 * jrDensity X := by
  rw [real_density,real_density,map_smul,map_smul,smul_apply,
    smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem colour_square (u : SeedPair) (t : ℝ) (X : IsoSpinor) :
    jrChargeDensity u 1 (t • X) = t^2 * jrChargeDensity u 1 X := by
  rw [real_colour,real_colour,map_smul,map_smul,smul_apply,map_smul,
    smul_eq_mul,smul_eq_mul,sq,mul_assoc,mul_neg,mul_neg]

end SeedCore.V5.ChargeC

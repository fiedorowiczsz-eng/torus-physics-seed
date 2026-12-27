import SeedCore.V5.Charge.ChargeCSources

/-!
# Pełny ślad izospinowy jako jawna droga obejścia

Zamiast pojedynczej wybranej linii danego ładunku bierzemy dwie
niezależne kopie o tym samym ładunku z jednakowym spinorem na dwóch
ortogonalnych liniach. Ich ślad kolorowy jest zerowy, a znormalizowany
ślad liczby odtwarza jedno pole Diraca. Dla obu znaków ładunku taka
konstrukcja używa czterech dubletów. To rachunek źródeł i operatora,
bez wniosków o globalnym przepływie.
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
open SeedCore.V5.B1Restrict (colourDensity pure_inner)
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {u : SeedPair} {K : Mat2}

theorem trace_charge_zero (hu : normSq u = 1) (hK : IsSu2Alg K) (P : DiracSpinor) :
    colourDensity K (mix u P 0) + colourDensity K (mix u 0 P) = 0 := by
  rw [split_colour hu hK, sub_self, mul_zero]

theorem trace_density (hu : normSq u = 1) (P : DiracSpinor) :
    (jrDensity (mix u P 0) + jrDensity (mix u 0 P)) / 2 = diracDensity P := by
  have hz : diracDensity 0 = 0 := by simp [diracDensity,normSq]
  rw [jrDensity_mix hu, jrDensity_mix hu, hz]
  ring

theorem trace_bond_zero (hu : normSq u = 1) (hK : IsSu2Alg K)
    (r : ℝ) (a : Fin 3) (z : ℂ) (P D : DiracSpinor) :
    jrBond r a (K * (z • (1 : Mat2))) (mix u P 0) (mix u D 0) +
      jrBond r a (K * (z • (1 : Mat2))) (mix u 0 P) (mix u 0 D) = 0 := by
  have hz : hop r 1 a 0 = 0 := by
    simpa only [zero_smul,add_zero] using hop_linear r 1 a 0 0 0 0
  simp only [jrBond, Matrix.mul_smul, Matrix.mul_one, onSpin_mix (hop_linear _ _ _),
    hz, actSpinor_smul, jrInner_smul, first_line_inner hu hK, pure_inner hu hK]
  ring

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Wszystkie trzy składowe, także dla niezerowego r i dowolnego A. -/
theorem trace_current_zero (hu : normSq u = 1) (hK : IsSu2Alg K) (r q : ℝ)
    (A : LinkArray n) (P : DiracField n) :
    jrCurrent K r (scalarLinks q A) (join u P 0) +
      jrCurrent K r (scalarLinks q A) (join u 0 P) = 0 := by
  funext a x
  simp only [Pi.add_apply, Pi.zero_apply, jrCurrent_eval, join, scalarLinks, productLinks,
    ← Complex.add_re, ← mul_add, trace_bond_zero hu hK, mul_zero, Complex.zero_re]

/-- Połówka sumy oznacza średnią po dwóch niezależnych kopiach. -/
def meanNumber (u : SeedPair) (r q : ℝ) (A : LinkArray n) (P : DiracField n) : LinkArray n :=
  (2 : ℝ)⁻¹ • (jrNumberCurrent r (scalarLinks q A) (join u P 0) +
    jrNumberCurrent r (scalarLinks q A) (join u 0 P))

theorem mean_number_eq (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n) (P : DiracField n) :
    meanNumber u r q A P = diracWilsonCurrent r q A P := by
  have hh := (negative_transport hu (-q) A P).number r
  rw [neg_neg, (pure_currents hu r (-q) A P).1.1, neg_neg] at hh
  rw [meanNumber, hh, (positive_transport hu q A P).number, (pure_currents hu r q A P).2.1,
    ← two_smul ℝ, inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem mean_electric_eq (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n)
    (P D : DiracField n) :
    (-q) • meanNumber u r (-q) A P + q • meanNumber u r q A D =
      q • twoSpeciesCurrent r q A D P := by
  rw [mean_number_eq hu,mean_number_eq hu]
  funext a x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, twoSpeciesCurrent]
  ring

/-- Przy g = 0 obie kopie danego ładunku zachowują wspólny spinor
pod działaniem pełnego operatora przy U = I. -/
theorem trace_operator (hu : normSq u = 1) (m r q : ℝ)
    (A : LinkArray n) (P : DiracField n) :
    let H := jrDiracH m r 0 (scalarLinks q A) (fun _ => blochHiggs u)
    let D := diracWilsonH m r q A P
    H (join u P 0) = join u D 0 ∧ H (join u 0 P) = join u 0 D := by
  have hn := negative_transport hu (-q) A P
  rw [neg_neg] at hn
  dsimp only
  rw [hn.operator, (positive_transport hu q A P).operator,
    jrDiracH_zero hu, jrDiracH_zero hu, neg_neg, dw_zero_input]
  exact ⟨rfl,rfl⟩

end SeedCore.V5.ChargeC

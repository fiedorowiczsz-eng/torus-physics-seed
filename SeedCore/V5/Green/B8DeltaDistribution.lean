import SeedCore.V5.Green.B8DeltaWeak
import Mathlib.Analysis.Distribution.Distribution

/-!
The integral theorem as an equality in Mathlib's space of distributions.
Both finite order (zero to two) and arbitrary smooth test functions are
covered, on every open domain with the usual restriction of the delta.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory TopologicalSpace InnerProductSpace Laplacian
open scoped Distributions

namespace SeedCore.V5.B8Delta

variable {Ω : Opens R3} {r s n : ℕ∞}

theorem lineTest_eq (h : s + 1 ≤ n) (v : R3) (φ : 𝓓^{n}(Ω, ℝ)) :
    ((TestFunction.lineDerivCLM ℝ v φ : 𝓓^{s}(Ω, ℝ)) : R3 → ℝ) = along v φ := by
  funext x
  rw [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le (𝕜 := ℝ) φ h]
  rfl

theorem distribution_second_derivative (hrs : r + 1 ≤ s) (hsn : s + 1 ≤ n)
    (v : R3) (φ : 𝓓^{n}(Ω, ℝ)) :
    Distribution.lineDerivCLM (k := s) (n := n) v
      (Distribution.lineDerivCLM (k := r) (n := s) v
        (Distribution.ofFun Ω green volume r)) φ =
      ∫ x, green x * along v (along v φ) x := by
  rw [Distribution.lineDerivCLM_apply, Distribution.lineDerivCLM_apply, neg_neg,
    Distribution.ofFun_apply (green_locallyIntegrable.locallyIntegrableOn Ω)]
  simp only [lineTest_eq hrs, lineTest_eq hsn, smul_eq_mul, mul_comm]

theorem distribution_trace (hrs : r + 1 ≤ s) (hsn : s + 1 ≤ n) (hn : 2 ≤ n)
    (Ω : Opens R3) (b : OrthonormalBasis (Fin 3) ℝ R3) :
    -(∑ i, Distribution.lineDerivCLM (k := s) (n := n) (b i)
      (Distribution.lineDerivCLM (k := r) (n := s) (b i)
        (Distribution.ofFun Ω green volume r))) =
      (Distribution.delta (0 : R3) : 𝓓'^{n}(Ω, ℝ)) := by
  ext φ
  have hφ : ContDiff ℝ 2 (φ : R3 → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr hn)
  have hc := φ.hasCompactSupport
  let ev : 𝓓'^{n}(Ω, ℝ) →+ ℝ :=
    { toFun := fun T ↦ T φ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let D := fun i ↦ Distribution.lineDerivCLM (k := s) (n := n) (b i)
    (Distribution.lineDerivCLM (k := r) (n := s) (b i) (Distribution.ofFun Ω green volume r))
  have hi (i : Fin 3) :
      Integrable (fun x ↦ green x * along (b i) (along (b i) φ) x) volume :=
    integrable_green_smul (along_continuous (along_contDiff hφ _) _)
      (along_compact (along_compact hc _) _)
  have he (i : Fin 3) : ev (D i) = ∫ x, green x * along (b i) (along (b i) φ) x :=
    distribution_second_derivative hrs hsn _ _
  change ev (-(∑ i, D i)) = φ 0
  rw [map_neg, map_sum]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ ↦ hi i), ← integral_neg]
  have htrace (x : R3) : Δ (φ : R3 → ℝ) x =
      ∑ i, along (b i) (along (b i) φ) x :=
    laplacian_eq_sum_along b hφ.contDiffAt
  simp_rw [← Finset.mul_sum, ← htrace, ← mul_neg]
  exact integral_green_neg_laplacian hφ hc

/-- Order-zero Green distribution differentiated twice, tested at order two. -/
theorem coulomb_distribution_C2 (Ω : Opens R3) (b : OrthonormalBasis (Fin 3) ℝ R3) :
    -(∑ i, Distribution.lineDerivCLM (k := 1) (n := 2) (b i)
      (Distribution.lineDerivCLM (k := 0) (n := 1) (b i)
        (Distribution.ofFun Ω green volume 0))) =
      (Distribution.delta (0 : R3) : 𝓓'^{2}(Ω, ℝ)) :=
  distribution_trace (by norm_num) (by norm_num) le_rfl Ω b

/-- The basis-free Mathlib Laplacian of the distribution on smooth tests. -/
theorem coulomb_distribution (Ω : Opens R3) :
    -(LineDeriv.laplacianCLM ℝ R3 𝓓'(Ω, ℝ) (Distribution.ofFun Ω green volume ⊤)) =
      (Distribution.delta (0 : R3) : 𝓓'(Ω, ℝ)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LineDeriv.laplacianCLM_eq_sum b]
  exact distribution_trace (r := ⊤) (s := ⊤) (n := ⊤) le_top le_top le_top Ω b

end SeedCore.V5.B8Delta

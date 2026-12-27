import SeedCore.V5.Green.B8DeltaElectricWeak
import SeedCore.V5.Green.B8DeltaDistributionLimit

/-!
The regular distribution associated to the electric field is the
negative distributional gradient of the potential. Its divergence is
the Dirac mass already at test order one, on every open domain.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory TopologicalSpace Filter
open scoped Distributions Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {r n : ℕ∞}

def electricDistribution (Ω : Opens R3) (n : ℕ∞) (a : Fin 3) : 𝓓'^{n}(Ω, ℝ) :=
  Distribution.ofFun Ω (fun x ↦ coulombField x a) volume n

theorem electricDistribution_apply {Ω : Opens R3} (a : Fin 3) (φ : 𝓓^{n}(Ω, ℝ)) :
    electricDistribution Ω n a φ = ∫ x, coulombField x a * φ x :=
  distribution_ofFun_real (coulombField_axis_locallyIntegrable a) φ

theorem electricDistribution_gradient (Ω : Opens R3) (a : Fin 3) (hr : r + 1 ≤ n) :
    -(Distribution.lineDerivCLM (k := r) (n := n) (axes a) (Distribution.ofFun Ω green volume r)) =
      electricDistribution Ω n a := by
  ext φ
  have hn : 1 ≤ n := (le_add_self : (1 : ℕ∞) ≤ r + 1).trans hr
  have hφ : ContDiff ℝ 1 (φ : R3 → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr hn)
  change -(Distribution.lineDerivCLM (k := r) (n := n) (axes a)
    (Distribution.ofFun Ω green volume r) φ) = _
  rw [Distribution.lineDerivCLM_apply, neg_neg, distribution_ofFun_real green_locallyIntegrable,
    electricDistribution_apply]
  simp only [lineTest_eq hr]
  exact (coulombField_weak_gradient a hφ φ.hasCompactSupport).symm

theorem electricDistribution_divergence (Ω : Opens R3) (hr : r + 1 ≤ n) :
    (∑ a, Distribution.lineDerivCLM (k := r) (n := n) (axes a) (electricDistribution Ω r a)) =
      (Distribution.delta (0 : R3) : 𝓓'^{n}(Ω, ℝ)) := by
  ext φ
  have hn : 1 ≤ n := (le_add_self : (1 : ℕ∞) ≤ r + 1).trans hr
  have hφ : ContDiff ℝ 1 (φ : R3 → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr hn)
  let ev : 𝓓'^{n}(Ω, ℝ) →+ ℝ :=
    { toFun := fun T ↦ T φ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let D := fun a ↦ Distribution.lineDerivCLM (k := r) (n := n) (axes a) (electricDistribution Ω r a)
  have he (a : Fin 3) : ev (D a) = ∫ x, coulombField x a • (-along (axes a) φ x) := by
    change Distribution.lineDerivCLM (k := r) (n := n) (axes a) (electricDistribution Ω r a) φ = _
    rw [Distribution.lineDerivCLM_apply, electricDistribution_apply]
    simp only [lineTest_eq hr, smul_eq_mul, mul_neg, integral_neg]
  change ev (∑ a, D a) = φ 0
  rw [map_sum]
  simp_rw [he]
  exact coulombField_gauss hφ φ.hasCompactSupport

theorem electricDistribution_C1 (Ω : Opens R3) :
    (∑ a, Distribution.lineDerivCLM (k := 0) (n := 1) (axes a) (electricDistribution Ω 0 a)) =
      (Distribution.delta (0 : R3) : 𝓓'^{1}(Ω, ℝ)) :=
  electricDistribution_divergence Ω (by norm_num)

theorem tendsto_negative_gradient_gridDistribution (Ω : Opens R3) (a : Fin 3) (hr : r + 1 ≤ n)
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ -(Distribution.lineDerivCLM (k := r) (n := n) (axes a)
      (gridDistribution Ω r (k j) (h j)))) l (𝓝 (electricDistribution Ω n a)) := by
  rw [← electricDistribution_gradient Ω a hr]
  exact (((Distribution.lineDerivCLM (Ω := Ω) (F := ℝ) (k := r) (n := n) (axes a)).continuous.tendsto
    _).comp (tendsto_gridDistribution Ω r hh hL)).neg

end SeedCore.V5.B8Delta

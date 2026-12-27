import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FinCases

/-! Euclidean coordinates and scalar derivatives in the SEED plane. -/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def coord (i : Fin 2) (x : ℝ → Plane) (t : ℝ) : ℝ := x t i

theorem plane_norm (q : Plane) :
    ‖q‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
  rw [← Fin.sum_univ_two (fun i => q i ^ 2), ← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg q)]

theorem plane_derivative {x : ℝ → Plane} {w : Plane} {t : ℝ} :
    HasDerivAt x w t ↔
      HasDerivAt (coord 0 x) (w 0) t ∧ HasDerivAt (coord 1 x) (w 1) t := by
  constructor
  · intro h
    exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t h,
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨h₀, h₁⟩
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    have h : HasDerivAt (fun u => e (x u)) (e w) t := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun u => e.symm (e (x u))) (e.symm (e w)) t at hd
    simpa only [e.symm_apply_apply] using hd

end SeedCore.V5.B5Ray

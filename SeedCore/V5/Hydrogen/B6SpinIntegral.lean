import SeedCore.V5.Hydrogen.B6SpinLadders
import SeedCore.V5.Hydrogen.B6SpinFlow
import SeedCore.V5.Hydrogen.B6SpinSUExp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Całkowanie generatorów spinu przez eksponentę macierzową -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix NormedSpace SeedCore.L5_SO4Spin
open scoped Matrix.Norms.Operator

/-- Różniczka mapy spinora w jego k-tą potęgę symetryczną. -/
theorem hasDerivAt_coherent (k : ℕ) {v : ℝ → Fin 2 → ℂ} {w : Fin 2 → ℂ} {t : ℝ}
    (h : HasDerivAt v w t) :
    HasDerivAt (fun s => coherent k (v s)) (coherentTangent k (v t) w) t := by
  apply hasDerivAt_pi.mpr
  intro r
  have d₀ := (hasDerivAt_pi.mp h 0).pow (k - r.val)
  have d₁ := (hasDerivAt_pi.mp h 1).pow r.val
  exact (d₀.const_mul (binomNorm k r)).mul d₁

/-- Czysta potęga ewoluuje z dokładnym generatorem SEED. -/
theorem hasDerivAt_coherent_exp (k : ℕ) (X : su2) (v : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => coherent k (exp (s • X.val) *ᵥ v))
      (spinLie k X *ᵥ coherent k (exp (t • X.val) *ᵥ v)) t := by
  rw [spinLie_coherent]
  exact hasDerivAt_coherent k (hasDerivAt_exp_mulVec X.val v t)

theorem coherent_exp (k : ℕ) (X : su2) (v : Fin 2 → ℂ) (t : ℝ) :
    coherent k (exp (t • X.val) *ᵥ v) = exp (t • spinLie k X) *ᵥ coherent k v := by
  have h := eq_exp_mulVec_of_hasDerivAt (spinLie k X)
    (fun s : ℝ => coherent k (exp (s • X.val) *ᵥ v)) (hasDerivAt_coherent_exp k X v) t
  rw [zero_smul, exp_zero, one_mulVec] at h
  exact h

theorem symPower_exp (k : ℕ) (X : su2) (t : ℝ) :
    symPower k (exp (t • X.val)) = exp (t • spinLie k X) := by
  apply coherent_ext_matrix
  intro v
  rw [symPower_coherent, coherent_exp]

/-- Całkowanie w dowolnym kierunku su(2), włącznie ze spinem zero. -/
theorem spinRep_exp (k : ℕ) (X : su2) :
    (spinRep k (suExp X)).val = exp (spinLie k X) := by
  rw [spinRep_val, suExp_val]
  simpa only [one_smul] using symPower_exp k X 1

theorem spinRep_exp_smul (k : ℕ) (X : su2) (t : ℝ) :
    (spinRep k (suExp (t • X))).val = exp (t • spinLie k X) := by
  rw [spinRep_exp, map_smul]

theorem matrix_exp_deriv_zero {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℝ => exp (t • M)) M 0 := by
  have h : HasDerivAt (fun t : ℝ => exp (t • M)) (M * exp ((0 : ℝ) • M)) 0 :=
    hasDerivAt_exp_smul_const' M (0 : ℝ)
  rw [zero_smul, exp_zero, mul_one] at h
  exact h

theorem spinRep_deriv (k : ℕ) (X : su2) :
    HasDerivAt (fun t : ℝ => (spinRep k (suExp (t • X))).val) (spinLie k X) 0 := by
  simp only [spinRep_exp_smul]
  exact matrix_exp_deriv_zero (spinLie k X)

theorem spinRep_axis (k : ℕ) (a : Fin 3) (t : ℝ) :
    (spinRep k (suExp (t • axis a))).val = exp (t • ((-Complex.I) • J k a)) := by
  rw [spinRep_exp_smul, spinLie_axis]

end SeedCore.V5.B6Spin
end

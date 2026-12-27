import SeedCore.V5.Hydrogen.B6SpinAngle
import SeedCore.V5.Hydrogen.B6SpinExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Globalny opis wykładniczy reprezentacji

Dowodzimy surjektywności eksponenty dla SU(2), również w obu punktach
centralnych. Wzór na działanie na powłoce nie zależy od wyboru logarytmu.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix NormedSpace SeedCore.L5_SO4Spin SeedCore.L5_SO4Shell

/-- Eksponenta macierzy o kwadracie −I, wyprowadzona z równania ewolucji. -/
theorem exp_of_sq_neg_one {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : M ^ 2 = -1) (t : ℝ) :
    exp (t • M) = Real.cos t • (1 : Matrix ι ι ℂ) + Real.sin t • M := by
  apply Matrix.mulVec_injective
  funext v
  let f : ℝ → ι → ℂ := fun s => Real.cos s • v + Real.sin s • (M *ᵥ v)
  have df (s : ℝ) : HasDerivAt f (M *ᵥ f s) s := by
    have hm : M *ᵥ f s = -Real.sin s • v + Real.cos s • (M *ᵥ v) := by
      unfold f
      rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, ← sq, hM, neg_mulVec,
        one_mulVec, smul_neg, neg_smul, add_comm]
    rw [hm]
    exact ((Real.hasDerivAt_cos s).smul_const v).add ((Real.hasDerivAt_sin s).smul_const (M *ᵥ v))
  have h := eq_exp_mulVec_of_hasDerivAt M f df t
  have h₀ : f 0 = v := by simp [f]
  rw [h₀] at h
  rw [add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec]
  exact h.symm

/-- Każdy element SU(2) jest pojedynczą eksponentą. -/
theorem suExp_surjective : Function.Surjective suExp := by
  intro g
  obtain ⟨t, X, _, _, hX, he⟩ := suAngle g
  refine ⟨t • X, Subtype.ext ?_⟩
  change exp (t • X.val) = g.val
  rw [exp_of_sq_neg_one X.val hX, ← he]

theorem pairExp_surjective : Function.Surjective pairExp := by
  rintro ⟨g, h⟩
  obtain ⟨X,rfl⟩ := suExp_surjective g
  obtain ⟨Y,rfl⟩ := suExp_surjective h
  exact ⟨(X,Y), rfl⟩

/-- Jeden z logarytmów. Nie zakładamy ciągłości wyboru. -/
def suLog (g : SU2) : su2 := (suExp_surjective g).choose

theorem suExp_suLog (g : SU2) : suExp (suLog g) = g := (suExp_surjective g).choose_spec

def pairLog (p : SU2 × SU2) : su2 × su2 := (suLog p.1, suLog p.2)

theorem pairExp_pairLog (p : SU2 × SU2) : pairExp (pairLog p) = p := by
  simp [pairExp, pairLog, suExp_suLog]

theorem spinRep_eq_exp (k : ℕ) (g : SU2) :
    (spinRep k g).val = exp (spinLie k (suLog g)) := by
  rw [← spinRep_exp, suExp_suLog]

/-- Wzór przez eksponentę dla każdego elementu grupy na dowolnej powłoce. -/
theorem pairRep_eq_exp (k : ℕ) (p : SU2 × SU2) :
    (pairRep k p).val = exp (pairLie k (pairLog p)) := by
  rw [← pairRep_exp, pairExp_pairLog]

/-- Zmiana logarytmów i ewentualna jednoczesna zmiana znaków dają tę samą macierz. -/
theorem pairLie_exp_independent (k : ℕ) {p q : su2 × su2}
    (h : pairExp p = pairExp q ∨ pairExp p = (centralNeg, centralNeg) * pairExp q) :
    exp (pairLie k p) = exp (pairLie k q) := by
  rw [← pairRep_exp, ← pairRep_exp]
  rcases h with h | h
  · rw [h]
  · rw [h, map_mul, pairRep_center, one_mul]

end SeedCore.V5.B6Spin
end

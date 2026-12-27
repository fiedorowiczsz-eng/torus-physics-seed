import SeedCore.V5.Sector.JetFiniteData
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Rachunek w algebrze różniczkowej

Wystarczy sprawdzić regularność oraz przynależność pochodnych dla generatorów.
Na trajektorii kolejne pochodne Liego dają kolejne pochodne czasowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F : X → X} {A : Subalgebra ℝ (X → ℝ)} {f g : X → ℝ}

theorem along_const (F : X → X) (r : ℝ) : along F (fun _ => r) = 0 := by
  funext x
  rw [along, fderiv_const_apply]
  rfl

theorem along_add (F : X → X) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    along F (f + g) = along F f + along F g := by
  funext x
  rw [along, fderiv_add (hf.differentiable_one x) (hg.differentiable_one x)]
  rfl

theorem along_mul (F : X → X) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    along F (f * g) = f * along F g + g * along F f := by
  funext x
  rw [along, fderiv_mul (hf.differentiable_one x) (hg.differentiable_one x)]
  rfl

/-- Kryterium na generatorach, także dla nieskończonego zbioru generatorów. -/
theorem differential_adjoin (F : X → X) (S : Set (X → ℝ))
    (hS : ∀ f ∈ S, ContDiff ℝ 1 f ∧ along F f ∈ Algebra.adjoin ℝ S) :
    Differential F (Algebra.adjoin ℝ S) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f h => exact hS f h
  | algebraMap r =>
    change ContDiff ℝ 1 (fun _ : X => r) ∧ along F (fun _ => r) ∈ Algebra.adjoin ℝ S
    rw [along_const]
    exact ⟨contDiff_const, zero_mem _⟩
  | add f g _ _ hf hg =>
    rw [along_add F hf.1 hg.1]
    exact ⟨hf.1.add hg.1, add_mem hf.2 hg.2⟩
  | mul f g h₁ h₂ hf hg =>
    rw [along_mul F hf.1 hg.1]
    exact ⟨hf.1.mul hg.1, add_mem (mul_mem h₁ hg.2) (mul_mem h₂ hf.2)⟩

theorem Differential.iterate_mem (hd : Differential F A) (hf : f ∈ A) (k : ℕ) :
    (along F)^[k] f ∈ A := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hd _ ih).2

/-- Reguła łańcuchowa nie wymaga regularności pola poza daną trajektorią. -/
theorem hasDerivAt_along (hf : ContDiff ℝ 1 f) {z : ℝ → X} {t : ℝ}
    (hz : HasDerivAt z (F (z t)) t) :
    HasDerivAt (fun s => f (z s)) (along F f (z t)) t :=
  (hf.differentiable_one (z t)).hasFDerivAt.comp_hasDerivAt t hz

/-- Zanik wzdłuż całej trajektorii pociąga zanik wszystkich pochodnych. -/
theorem Differential.iterate_zero (hd : Differential F A) (hf : f ∈ A)
    {z : ℝ → X} (hz : ∀ t, HasDerivAt z (F (z t)) t)
    (h : ∀ t, f (z t) = 0) (k : ℕ) (u : ℝ) : (along F)^[k] f (z u) = 0 := by
  induction k generalizing u with
  | zero => exact h u
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hv := hasDerivAt_along (hd _ (hd.iterate_mem hf k)).1 (hz u)
    rw [show (fun t => (along F)^[k] f (z t)) = (fun _ => 0) from funext ih] at hv
    exact hv.unique (hasDerivAt_const u (0 : ℝ))

end SeedCore.V5.JetFinite

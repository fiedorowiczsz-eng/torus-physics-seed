import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Propagacja zera przez jednorodny układ liniowy

Ciągły operator jest ograniczony na każdym zwartym przedziale czasu.
Stosujemy jednoznaczność w przedziale zawierającym obie chwile, także
gdy punkt pomiaru jest późniejszy od badanego punktu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.JetFinite

open Set
open scoped NNReal

/-- Nie żądamy jednej stałej Lipschitza na całej prostej czasu. -/
theorem linear_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E →L[ℝ] E} (hB : Continuous B) {y : ℝ → E}
    (hy : ∀ t, HasDerivAt y (B t (y t)) t) {u : ℝ} (hu : y u = 0)
    (t : ℝ) : y t = 0 := by
  let a := min u t - 1
  let b := max u t + 1
  have hu' : u ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt (lt_add_one _)⟩
  have ht : t ∈ Ioo a b :=
    ⟨(sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hB.nnNorm.continuousOn
  refine ODE_solution_unique_of_mem_Ioo (K := K) (v := fun s x => B s x)
    (s := fun _ => univ) (f := y) (g := fun _ => 0) ?_ hu'
    (fun s _ => ⟨hy s, mem_univ _⟩) ?_ hu ht
  · intro s hs
    exact ((B s).lipschitzWith.weaken (hK (mem_image_of_mem _ (Ioo_subset_Icc_self hs)))).lipschitzOnWith
  · intro s _
    rw [map_zero]
    exact ⟨hasDerivAt_const s 0, mem_univ _⟩

/-- Wersja współrzędnościowa. Kolumny macierzy tworzą sumę operatorów rzędu
co najwyżej jeden, więc ciągłość współczynników wystarcza do ciągłości w normie. -/
theorem system_zero {ι : Type} [Fintype ι] {c : ι → ι → ℝ → ℝ}
    (hc : ∀ i j, Continuous (c i j)) {y : ℝ → ι → ℝ}
    (hy : ∀ t i, HasDerivAt (fun s => y s i) (∑ j, c i j t * y t j) t)
    {u : ℝ} (hu : ∀ i, y u i = 0) (t : ℝ) (i : ι) : y t i = 0 := by
  let col (j : ι) := StrongDual.smulRightL ℝ (ι → ℝ) (ι → ℝ) (ContinuousLinearMap.proj j)
  let B : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun s => ∑ j, col j (fun k => c k j s)
  have hB : Continuous B := by
    exact continuous_finsetSum _ fun j _ =>
      (col j).continuous.comp (continuous_pi fun k => hc k j)
  have hBapp (s : ℝ) (v : ι → ℝ) (k : ι) : B s v k = ∑ j, c k j s * v j := by
    dsimp only [B]
    rw [sum_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm (v j) (c k j s)
  have hv (s : ℝ) : HasDerivAt y (B s (y s)) s := by
    apply hasDerivAt_pi.mpr
    intro k
    rw [hBapp]
    exact hy s k
  exact congrFun (linear_zero hB hv (funext hu) t) i

end SeedCore.V5.JetFinite

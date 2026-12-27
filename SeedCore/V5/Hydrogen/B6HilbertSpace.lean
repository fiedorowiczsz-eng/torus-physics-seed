import SeedCore.L5_HydrogenLevels
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# B6.1. Dopełnienie algebraicznej przestrzeni stanów związanych

Na każdej powłoce używamy iloczynu skalarnego euklidesowego. Indeks k odpowiada
liczbie głównej n = k + 1. Przenosimy normę sumy Hilberta na oryginalną sumę
algebraiczną i identyfikujemy jej dopełnienie za pomocą izometrii liniowej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels
open UniformSpace Filter
open scoped DirectSum TensorProduct

/-- Przestrzeń Hilberta jednej powłoki w bazie iloczynu tensorowego. -/
abbrev Block (k : ℕ) := EuclideanSpace ℂ (PairIndex k)

/-- Zewnętrzna suma Hilberta wszystkich powłok. -/
abbrev Hilbert := ↥(lp Block 2)

/-- Zachowujemy współrzędne bazy i zmieniamy strukturę normowaną. -/
def blockChart (k : ℕ) : Level k ≃ₗ[ℂ] Block k :=
  (WithLp.linearEquiv 2 ℂ (Level k)).symm

@[simp] theorem blockChart_apply (k : ℕ) (u : Level k) (p : PairIndex k) :
    blockChart k u p = u p := rfl

/-- Współrzędne tensora z modułu bazowego, teraz w normie euklidesowej. -/
def tensorBlockChart (k : ℕ) : V k ⊗[ℂ] V k ≃ₗ[ℂ] Block k :=
  (tensorChart k).trans (blockChart k)

theorem block_finrank (k : ℕ) : Module.finrank ℂ (Block k) = (k + 1)^2 :=
  (blockChart k).finrank_eq.symm.trans (level_dimension k)

/-- Skończony nośnik daje sumowalność kwadratów. -/
theorem bound_memℓp (v : BoundSpace) :
    Memℓp (fun k => blockChart k (v k)) 2 := by
  refine Memℓp.of_exponent_ge (q := 0) (memℓp_zero ?_) (by simp)
  exact (DFinsupp.finite_support v).subset fun k hk hz =>
    hk (by rw [hz, map_zero])

/-- Kanoniczna inkluzja skończonych stanów do sumy Hilberta. -/
def includeBound : BoundSpace →ₗ[ℂ] Hilbert where
  toFun v := ⟨fun k => blockChart k (v k), bound_memℓp v⟩
  map_add' v w := lp.ext (funext fun k => map_add (blockChart k) (v k) (w k))
  map_smul' c v := lp.ext (funext fun k => map_smul (blockChart k) c (v k))

@[simp] theorem includeBound_apply (v : BoundSpace) (k : ℕ) :
    includeBound v k = blockChart k (v k) := rfl

theorem includeBound_injective : Function.Injective includeBound := by
  intro v w h
  exact DirectSum.ext fun k => (blockChart k).injective
    (congrArg (fun x : Hilbert => x k) h)

@[simp] theorem includeBound_lof (k : ℕ) (u : Level k) :
    includeBound (DirectSum.lof ℂ ℕ Level k u) =
      lp.single (E := Block) 2 k (blockChart k u) := by
  refine lp.ext (funext fun j => ?_)
  rw [includeBound_apply, DirectSum.lof_eq_of]
  by_cases h : j = k
  · subst j
    rw [DirectSum.of_eq_same, lp.single_apply_self]
  rw [DirectSum.of_eq_of_ne k j u h, map_zero, lp.single_apply_ne _ _ _ h]

/-- Każdy pojedynczy blok ma preobraz w algebraicznej sumie prostej. -/
theorem single_mem_range_includeBound (k : ℕ) (u : Block k) :
    lp.single (E := Block) 2 k u ∈ LinearMap.range includeBound := by
  refine ⟨DirectSum.lof ℂ ℕ Level k ((blockChart k).symm u), ?_⟩
  rw [includeBound_lof, LinearEquiv.apply_symm_apply]

/-- Skończone sumy składowych zbiegają w normie do dowolnego stanu. -/
theorem includeBound_denseRange : DenseRange includeBound := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
    (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem (LinearMap.range includeBound)
    (fun k _ => single_mem_range_includeBound k (x k))

/-- Jedna niezerowa składowa wystarcza do otrzymania niezerowego stanu. -/
theorem single_ne_zero {k : ℕ} {u : Block k} (hu : u ≠ 0) :
    lp.single (E := Block) 2 k u ≠ 0 := by
  intro h
  have hh := congrArg (fun x : Hilbert => x k) h
  rw [lp.single_apply_self] at hh
  exact hu hh

scoped instance hilbertNontrivial : Nontrivial Hilbert := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Block 0)
  exact ⟨_, 0, single_ne_zero hu⟩

/-- Norma w pełnej sumie jest wyznaczona przez wszystkie współrzędne. -/
theorem norm_sq_eq_tsum (x : Hilbert) :
    ‖x‖ ^ 2 = ∑' k, ∑ p : PairIndex k, ‖x k p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by simp) x
  norm_cast at h
  rw [h]
  exact tsum_congr fun k => PiLp.norm_sq_eq_of_L2 _ (x k)

/-! Instancje struktury na sumie algebraicznej działają w tej przestrzeni nazw. -/

scoped instance boundNormedAddCommGroup : NormedAddCommGroup BoundSpace :=
  NormedAddCommGroup.induced _ _ includeBound includeBound_injective

scoped instance boundInnerProductSpace : InnerProductSpace ℂ BoundSpace :=
  InnerProductSpace.induced includeBound

/-- Konkretna formuła dla normy na stanach o skończonym nośniku. -/
theorem bound_norm_sq (v : BoundSpace) :
    ‖v‖ ^ 2 = ∑' k, ∑ p : PairIndex k, ‖v k p‖ ^ 2 :=
  norm_sq_eq_tsum (includeBound v)

def includeBoundIsometry : BoundSpace →ₗᵢ[ℂ] Hilbert where
  toLinearMap := includeBound
  norm_map' _ := rfl

/-- Identyfikacja z dopełnieniem w sensie Mathlib. -/
def completionEquiv : Completion BoundSpace ≃ₗᵢ[ℂ] Hilbert :=
  (LinearEquiv.refl ℂ BoundSpace).extendOfIsometry
    (Completion.toComplₗᵢ : BoundSpace →ₗᵢ[ℂ] Completion BoundSpace).toLinearMap includeBound
    Completion.denseRange_coe includeBound_denseRange
    (fun v => (Completion.norm_coe v).symm)

@[simp] theorem completionEquiv_coe (v : BoundSpace) :
    completionEquiv (v : Completion BoundSpace) = includeBound v :=
  LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ BoundSpace)
    (Completion.toComplₗᵢ : BoundSpace →ₗᵢ[ℂ] Completion BoundSpace).toLinearMap includeBound
    Completion.denseRange_coe includeBound_denseRange
    (fun w => (Completion.norm_coe w).symm) v

end SeedCore.V5.B6Hilbert
end

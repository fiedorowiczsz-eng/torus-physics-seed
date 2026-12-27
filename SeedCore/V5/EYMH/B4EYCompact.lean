import SeedCore.V5.EYMH.B4EYParts
import SeedCore.V5.EYMH.B4EYStationary
import SeedCore.V5.EYMH.B4EYSmoothWeak

/-! # Testy gładkie o zwartym nośniku i równania na domknięciu -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B4EY

open Set

variable {a b αG lam : ℝ} {f : Fields}

theorem Test.single_dir {φ : ℝ → ℝ} (h : Test a b φ) (i j : Coord) :
    Test a b (single i φ j) := by
  unfold single
  split
  · exact h
  · exact ⟨contDiff_zero_fun, by simp only [tsupport_zero, empty_subset]⟩

def CompactStationary (αG lam a b : ℝ) (f : Fields) : Prop :=
  ∀ v, (∀ i, Test a b (v i)) →
    HasDerivAt (fun t => action αG lam a b (vary f v t)) 0 0

theorem Stationary.compact (hs : Stationary αG lam a b f) :
    CompactStationary αG lam a b f :=
  fun v hv => hs v (fun i => (hv i).c1) (fun i => (hv i).ends)

/-- Wersja C¹ z małymi testami, bez różniczkowania pędów w założeniach. -/
theorem compact_iff_stationary_c1 (αG lam : ℝ) (ha : 0 < a) (hab : a < b) (hf : Regular a b f) :
    CompactStationary αG lam a b f ↔ Stationary αG lam a b f := by
  refine ⟨?_, Stationary.compact⟩
  intro hs
  rw [stationary_univ, stationaryIn_iff_weak univ αG lam ha hab.le hf]
  intro i _
  apply (weak_iff_smooth hab (hf.cont_momentum ha αG i) (hf.cont_force ha αG lam i)).mpr
  intro φ hφ
  exact (first_variation_single αG lam ha hab.le hf i hφ.c1).unique (hs _ (hφ.single_dir i))

theorem CompactStationary.residual_zero (hs : CompactStationary αG lam a b f)
    (ha : 0 < a) (hab : a < b) (hf : ClassicalData a b f) (i : Coord) :
    ∀ r ∈ Icc a b, residual αG lam f i r = 0 := by
  apply fundamental_lemma hab (hf.cont_residual ha αG lam i)
  intro φ hφ
  have he := (first_variation_single αG lam ha hab.le hf.reg i hφ.c1).unique
    (hs _ (hφ.single_dir i))
  rw [parts_component αG lam ha hab.le hf i hφ.c1, hφ.ends.1, hφ.ends.2,
    mul_zero, mul_zero, sub_zero, zero_add] at he
  exact he

theorem compact_iff_euler_closed (αG lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : ClassicalData a b f) :
    CompactStationary αG lam a b f ↔ ∀ r ∈ Icc a b, EulerLagrangeAt αG lam f r := by
  constructor
  · intro hs r hr i
    exact (residual_zero_iff αG lam ha hf hr i).mp (hs.residual_zero ha hab hf i r hr)
  · intro he
    exact ((stationary_iff_euler αG lam ha hab hf.reg).mpr
      (fun r hr => he r (mem_Icc_of_Ioo hr))).compact

theorem stationary_iff_euler_closed (αG lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : ClassicalData a b f) :
    Stationary αG lam a b f ↔ ∀ r ∈ Icc a b, EulerLagrangeAt αG lam f r :=
  ⟨fun hs => (compact_iff_euler_closed αG lam ha hab hf).mp hs.compact,
    fun he => (stationary_iff_euler αG lam ha hab hf.reg).mpr fun r hr => he r (mem_Icc_of_Ioo hr)⟩

theorem stationary_iff_compact (αG lam : ℝ) (ha : 0 < a) (hab : a < b)
    (hf : ClassicalData a b f) :
    Stationary αG lam a b f ↔ CompactStationary αG lam a b f :=
  (stationary_iff_euler_closed αG lam ha hab hf).trans
    (compact_iff_euler_closed αG lam ha hab hf).symm

end SeedCore.V5.B4EY

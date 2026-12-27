import SeedCore.V5.Hydrogen.B6HilbertCompact
import SeedCore.V5.Hydrogen.B6HilbertEigen
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Perfect

/-!
# B6.1. Widmo w algebrze operatorów ograniczonych

Domkniętość widma i granica poziomów dają obecność zera. Alternatywa Fredholma
dla udowodnionej granicy operatorów skończonego rzędu wyklucza pozostałe punkty
poza wartościami własnymi. Badamy też punkty skupienia w topologii zespolonej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels Module Filter Topology

theorem energy_mem_spectrum (e : ℝ) (k : ℕ) :
    (energy e k : ℂ) ∈ spectrum ℂ (pauliH_hilbert e) := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact (pauliH_hilbert_hasEigenvalue e k).mem_spectrum

theorem zero_mem_spectrum (e : ℝ) : (0 : ℂ) ∈ spectrum ℂ (pauliH_hilbert e) :=
  (spectrum.isClosed ℂ (pauliH_hilbert e)).mem_of_tendsto
    (energy_tendsto_zero e) (Eventually.of_forall (energy_mem_spectrum e))

/-- Dokładne widmo wraz z punktem granicznym. Formuła działa także przy e = 0. -/
theorem pauliH_hilbert_spectrum (e : ℝ) :
    spectrum ℂ (pauliH_hilbert e) = insert 0 (Set.range fun k => (energy e k : ℂ)) := by
  ext z
  constructor
  · intro hz
    by_cases h : z = 0
    · exact Or.inl h
    exact Or.inr ((pauliH_hilbert_hasEigenvalue_iff e z).mp
      (((pauliH_hilbert_compact e).hasEigenvalue_iff_mem_spectrum h).mpr hz))
  · rintro (rfl | ⟨k, rfl⟩)
    · exact zero_mem_spectrum e
    · exact energy_mem_spectrum e k

/-- Ta sama formuła przy indeksacji liczbą główną n ≥ 1. -/
theorem pauliH_hilbert_spectrum_principal (e : ℝ) :
    spectrum ℂ (pauliH_hilbert e) =
      {0} ∪ {z : ℂ | ∃ n : ℕ, 1 ≤ n ∧ z = -(e : ℂ) / (n : ℂ)^2} := by
  rw [pauliH_hilbert_spectrum]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  apply or_congr_right
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Nat.succ_pos k, by simp [energy]⟩
  · rintro ⟨_ | k, hn, rfl⟩
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · exact ⟨k, by simp [energy]⟩

/-- Dokładna relacja z widmem algebraicznym. -/
theorem pauliH_hilbert_spectrum_eq_closure (e : ℝ) :
    spectrum ℂ (pauliH_hilbert e) = closure (spectrum ℂ (pauliH e)) := by
  rw [pauli_spectrum]
  apply Set.Subset.antisymm
  · rw [pauliH_hilbert_spectrum]
    exact Set.insert_subset
      (mem_closure_of_tendsto (energy_tendsto_zero e) (Eventually.of_forall Set.mem_range_self))
      subset_closure
  · exact closure_minimal (Set.range_subset_iff.mpr (energy_mem_spectrum e))
      (spectrum.isClosed ℂ _)

/-- Dla dodatniej skali wartości własne leżą w dowolnym otoczeniu zera
i są różne od zera. -/
theorem zero_accPt_spectrum {e : ℝ} (he : 0 < e) :
    AccPt (0 : ℂ) (𝓟 (spectrum ℂ (pauliH_hilbert e))) := by
  refine accPt_iff_nhds.mpr fun U hU => ?_
  obtain ⟨k, hk⟩ := ((energy_tendsto_zero e).eventually hU).exists
  exact ⟨(energy e k : ℂ), ⟨hk, energy_mem_spectrum e k⟩, energy_ne_zero he k⟩

/-- W pewnym otoczeniu każdego niezerowego punktu występuje najwyżej skończenie
wiele wartości spektralnych. -/
theorem accPt_spectrum_eq_zero (e : ℝ) {z : ℂ}
    (h : AccPt z (𝓟 (spectrum ℂ (pauliH_hilbert e)))) : z = 0 := by
  by_contra hz
  obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((energy_tendsto_zero e).eventually hV)
  apply Set.Infinite.of_accPt (h.nhds_inter hU)
  refine ((Set.finite_Iio N).image (fun k => (energy e k : ℂ))).subset ?_
  rintro w ⟨hw, hs⟩
  rw [pauliH_hilbert_spectrum] at hs
  rcases hs with rfl | ⟨k, rfl⟩
  · exact False.elim (Set.disjoint_left.mp hd hw (mem_of_mem_nhds hV))
  refine ⟨k, ?_, rfl⟩
  exact lt_of_not_ge (fun hk => Set.disjoint_left.mp hd hw (hN k hk))

theorem accPt_spectrum_iff {e : ℝ} (he : 0 < e) (z : ℂ) :
    AccPt z (𝓟 (spectrum ℂ (pauliH_hilbert e))) ↔ z = 0 :=
  ⟨accPt_spectrum_eq_zero e, fun hz => hz.symm ▸ zero_accPt_spectrum he⟩

end SeedCore.V5.B6Hilbert
end

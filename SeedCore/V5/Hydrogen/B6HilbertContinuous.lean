import SeedCore.V5.Hydrogen.B6HilbertSpectrum

/-!
# B6.1. Widmo ciągłe i przypadek zerowej skali

Przyjmujemy standardową definicję widma ciągłego przez iniektywność, gęsty
obraz i brak surjektywności operatora przesuniętego. Wszystkie trzy warunki
sprawdzamy osobno. Przy e = 0 operator jest zerowy i klasyfikacja zera się zmienia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels Module Filter Topology

/-- Widmo ciągłe operatora ograniczonego na naszej przestrzeni zespolonej. -/
def continuousSpectrum (T : Hilbert →L[ℂ] Hilbert) : Set ℂ :=
  {z : ℂ | Function.Injective (T - z • (1 : Hilbert →L[ℂ] Hilbert)) ∧
    DenseRange (T - z • (1 : Hilbert →L[ℂ] Hilbert)) ∧
    ¬ Function.Surjective (T - z • (1 : Hilbert →L[ℂ] Hilbert))}

theorem continuousSpectrum_subset_spectrum (T : Hilbert →L[ℂ] Hilbert) :
    continuousSpectrum T ⊆ spectrum ℂ T := by
  intro z hz
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← IsUnit.neg_iff, neg_sub,
    ContinuousLinearMap.isUnit_iff_bijective]
  exact fun h => hz.2.2 h.2

theorem continuousSpectrum_not_eigenvalue {T : Hilbert →L[ℂ] Hilbert} {z : ℂ}
    (hz : z ∈ continuousSpectrum T) : ¬ End.HasEigenvalue (T : End ℂ Hilbert) z := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hm : (T - z • (1 : Hilbert →L[ℂ] Hilbert)) x = 0 := by
    change T x - z • x = 0
    exact sub_eq_zero.mpr hx.apply_eq_smul
  exact hx.2 (hz.1 (hm.trans (map_zero _).symm))

theorem zero_not_eigenvalue {e : ℝ} (he : 0 < e) :
    ¬ End.HasEigenvalue (pauliH_hilbert e : End ℂ Hilbert) 0 := by
  rw [pauliH_hilbert_hasEigenvalue_iff]
  rintro ⟨k, hk⟩
  exact energy_ne_zero he k hk

theorem pauliH_hilbert_injective {e : ℝ} (he : 0 < e) :
    Function.Injective (pauliH_hilbert e) := by
  have h := zero_not_eigenvalue he
  rw [End.hasEigenvalue_iff, End.eigenspace_zero, not_ne_iff, LinearMap.ker_eq_bot] at h
  exact h

/-- Na sumie algebraicznej można podzielić przez energie powłok. -/
theorem includeBound_mem_range {e : ℝ} (he : 0 < e) (v : BoundSpace) :
    includeBound v ∈ Set.range (pauliH_hilbert e) := by
  refine ⟨includeBound (diagonal (fun k => (energy e k : ℂ)⁻¹) v), ?_⟩
  rw [pauliH_hilbert_includeBound]
  apply congrArg includeBound
  refine DirectSum.ext fun k => ?_
  rw [pauliH, diagonal_apply, diagonal_apply, smul_inv_smul₀ (energy_ne_zero he k)]

theorem pauliH_hilbert_denseRange {e : ℝ} (he : 0 < e) : DenseRange (pauliH_hilbert e) := by
  refine Dense.mono ?_ includeBound_denseRange
  rintro _ ⟨v, rfl⟩
  exact includeBound_mem_range he v

/-- Bijekcja Banacha dawałaby ograniczoną odwrotność, co wyklucza 0 w widmie. -/
theorem pauliH_hilbert_not_surjective {e : ℝ} (he : 0 < e) :
    ¬ Function.Surjective (pauliH_hilbert e) := by
  intro hs
  exact (spectrum.zero_mem_iff ℂ).mp (zero_mem_spectrum e)
    (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨pauliH_hilbert_injective he, hs⟩)

theorem pauliH_hilbert_range_not_closed {e : ℝ} (he : 0 < e) :
    ¬ IsClosed (Set.range (pauliH_hilbert e)) := by
  intro hc
  have hr := (pauliH_hilbert_denseRange he).closure_range
  rw [hc.closure_eq] at hr
  exact pauliH_hilbert_not_surjective he (Set.range_eq_univ.mp hr)

theorem zero_mem_continuousSpectrum {e : ℝ} (he : 0 < e) :
    (0 : ℂ) ∈ continuousSpectrum (pauliH_hilbert e) := by
  have hz : pauliH_hilbert e - (0 : ℂ) • (1 : Hilbert →L[ℂ] Hilbert) =
      pauliH_hilbert e := by
    refine ContinuousLinearMap.ext fun x => ?_
    change pauliH_hilbert e x - (0 : ℂ) • x = pauliH_hilbert e x
    rw [zero_smul, sub_zero]
  rw [continuousSpectrum, Set.mem_ofPred_eq, hz]
  exact ⟨pauliH_hilbert_injective he, pauliH_hilbert_denseRange he,
    pauliH_hilbert_not_surjective he⟩

/-- Przy dodatniej skali jedynym punktem widma ciągłego jest 0. -/
theorem pauliH_hilbert_continuousSpectrum {e : ℝ} (he : 0 < e) :
    continuousSpectrum (pauliH_hilbert e) = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (zero_mem_continuousSpectrum he))
  intro z hz
  have hs := continuousSpectrum_subset_spectrum _ hz
  rw [pauliH_hilbert_spectrum] at hs
  rcases hs with rfl | ⟨k, rfl⟩
  · exact Set.mem_singleton _
  exact False.elim (continuousSpectrum_not_eigenvalue hz (pauliH_hilbert_hasEigenvalue e k))

/-- Podsumowanie klasyfikacji zera wraz z własnościami obrazu. -/
theorem zero_spectral_status {e : ℝ} (he : 0 < e) :
    (0 : ℂ) ∈ spectrum ℂ (pauliH_hilbert e) ∧
    AccPt (0 : ℂ) (𝓟 (spectrum ℂ (pauliH_hilbert e))) ∧
    ¬ End.HasEigenvalue (pauliH_hilbert e : End ℂ Hilbert) 0 ∧
    (0 : ℂ) ∈ continuousSpectrum (pauliH_hilbert e) ∧
    Function.Injective (pauliH_hilbert e) ∧ DenseRange (pauliH_hilbert e) ∧
    ¬ Function.Surjective (pauliH_hilbert e) :=
  ⟨zero_mem_spectrum e, zero_accPt_spectrum he, zero_not_eigenvalue he,
    zero_mem_continuousSpectrum he, pauliH_hilbert_injective he,
    pauliH_hilbert_denseRange he, pauliH_hilbert_not_surjective he⟩

/-- Zbiorcza wersja B6.1 przy jedynym założeniu fizycznym o dodatniej skali. -/
theorem pauliH_hilbert_solution {e : ℝ} (he : 0 < e) :
    let T := pauliH_hilbert e
    (∀ v, T (includeBound v) = includeBound (pauliH e v)) ∧
    ‖T‖ = e ∧ IsSelfAdjoint T ∧
    (∀ N, FiniteDimensional ℂ (LinearMap.range (cutoffH e N).toLinearMap)) ∧
    Tendsto (cutoffH e) atTop (𝓝 T) ∧ IsCompactOperator T ∧
    spectrum ℂ T = insert 0 (Set.range fun k => (energy e k : ℂ)) ∧
    (∀ z, AccPt z (𝓟 (spectrum ℂ T)) ↔ z = 0) ∧
    continuousSpectrum T = {0} ∧ ¬ End.HasEigenvalue (T : End ℂ Hilbert) 0 ∧
    (∀ z, End.HasEigenvalue (T : End ℂ Hilbert) z ↔ ∃! k, (energy e k : ℂ) = z) ∧
    ∀ k, finrank ℂ (End.eigenspace (T : End ℂ Hilbert) (energy e k : ℂ)) = (k + 1)^2 :=
  ⟨pauliH_hilbert_includeBound e, (pauliH_hilbert_norm e).trans (abs_of_pos he),
    pauliH_hilbert_selfAdjoint e, cutoffH_finiteRank e, cutoffH_tendsto e,
    pauliH_hilbert_compact e, pauliH_hilbert_spectrum e, accPt_spectrum_iff he,
    pauliH_hilbert_continuousSpectrum he, zero_not_eigenvalue he,
    pauliH_hilbert_bound_levels he, pauliH_hilbert_multiplicity he⟩

theorem pauliH_hilbert_zero : pauliH_hilbert 0 = 0 := by
  rw [← norm_eq_zero, pauliH_hilbert_norm, abs_zero]

theorem zero_scale_spectrum : spectrum ℂ (pauliH_hilbert 0) = {0} := by
  rw [pauliH_hilbert_spectrum]
  simp [energy]

/-- Kontrprzykład dla pominięcia warunku na skalę. Zero jest izolowaną wartością
własną, a odpowiednia przestrzeń własna jest całą sumą Hilberta. -/
theorem zero_scale_counterexample :
    pauliH_hilbert 0 = 0 ∧
    spectrum ℂ (pauliH_hilbert 0) = {0} ∧
    End.eigenspace (pauliH_hilbert 0 : End ℂ Hilbert) 0 = ⊤ ∧
    End.HasEigenvalue (pauliH_hilbert 0 : End ℂ Hilbert) 0 ∧
    ¬ AccPt (0 : ℂ) (𝓟 (spectrum ℂ (pauliH_hilbert 0))) ∧
    (0 : ℂ) ∉ continuousSpectrum (pauliH_hilbert 0) := by
  have hv : End.HasEigenvalue (pauliH_hilbert 0 : End ℂ Hilbert) 0 :=
    (pauliH_hilbert_hasEigenvalue_iff _ _).mpr ⟨0, by simp [energy]⟩
  refine ⟨pauliH_hilbert_zero, zero_scale_spectrum, ?_, hv, ?_,
    fun h => continuousSpectrum_not_eigenvalue h hv⟩
  · rw [pauliH_hilbert_zero, End.eigenspace_zero]
    exact LinearMap.ker_zero
  · rw [zero_scale_spectrum]
    exact fun h => Set.Infinite.of_accPt h (Set.finite_singleton _)

end SeedCore.V5.B6Hilbert
end

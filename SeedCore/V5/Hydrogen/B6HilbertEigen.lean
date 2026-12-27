import SeedCore.V5.Hydrogen.B6HilbertOperator

/-!
# B6.1. Widmo punktowe oraz przeniesienie przestrzeni własnych

Każdy niezerowy wektor własny ma niezerową współrzędną na pewnej powłoce.
Dla e > 0 różne powłoki mają różne energie, więc taki wektor jest wsparty na
jednej powłoce i pochodzi ze skończonej sumy algebraicznej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels Module
open scoped TensorProduct

theorem eigenspace_component_zero {e : ℝ} {z : ℂ} {x : Hilbert}
    (hx : x ∈ End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) z) (k : ℕ)
    (hk : (energy e k : ℂ) ≠ z) : x k = 0 := by
  have h : ((energy e k : ℂ) - z) • x k = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (congrArg (fun y : Hilbert => y k) (End.mem_eigenspace_iff.mp hx))
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hk)

theorem pauliH_hilbert_hasEigenvalue (e : ℝ) (k : ℕ) :
    End.HasEigenvalue (pauliH_hilbert e : End ℂ Hilbert) (energy e k : ℂ) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Block k)
  exact End.hasEigenvalue_of_hasEigenvector (x := lp.single (E := Block) 2 k u)
    ⟨End.mem_eigenspace_iff.mpr (pauliH_hilbert_single e k u), single_ne_zero hu⟩

theorem pauliH_hilbert_hasEigenvalue_iff (e : ℝ) (z : ℂ) :
    End.HasEigenvalue (pauliH_hilbert e : End ℂ Hilbert) z ↔ ∃ k, (energy e k : ℂ) = z := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    by_contra hn
    exact hx.2 (lp.ext (funext fun k =>
      eigenspace_component_zero hx.1 k (fun hk => hn ⟨k, hk⟩)))
  · rintro ⟨k, rfl⟩
    exact pauliH_hilbert_hasEigenvalue e k

theorem pauliH_hilbert_pointSpectrum (e : ℝ) (z : ℂ) :
    End.HasEigenvalue (pauliH_hilbert e : End ℂ Hilbert) z ↔ (pauliH e).HasEigenvalue z := by
  rw [pauliH_hilbert_hasEigenvalue_iff, pauliH, diagonal_eigen_iff]

theorem pauliH_hilbert_bound_levels {e : ℝ} (he : 0 < e) (z : ℂ) :
    End.HasEigenvalue (pauliH_hilbert e : End ℂ Hilbert) z ↔ ∃! k, (energy e k : ℂ) = z :=
  (pauliH_hilbert_pointSpectrum e z).trans (bound_levels he z)

/-- Wektor własny jest dokładnie swoją k-tą składową wstrzykniętą w sumę Hilberta. -/
theorem eigenspace_support_one {e : ℝ} (he : 0 < e) (k : ℕ) {x : Hilbert}
    (hx : x ∈ End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) (energy e k : ℂ)) :
    lp.single (E := Block) 2 k (x k) = x := by
  refine lp.ext (funext fun j => ?_)
  by_cases hj : j = k
  · subst j
    rw [lp.single_apply_self]
  rw [lp.single_apply_ne _ _ _ hj]
  exact (eigenspace_component_zero hx j
    (fun h => hj (energy_injective he (Complex.ofReal_injective h)))).symm

theorem includeBound_mem_eigenspace_iff (e : ℝ) (z : ℂ) (v : BoundSpace) :
    includeBound v ∈ End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) z ↔
      v ∈ (pauliH e).eigenspace z := by
  rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff]
  change pauliH_hilbert e (includeBound v) = z • includeBound v ↔ _
  rw [pauliH_hilbert_includeBound, ← map_smul, includeBound_injective.eq_iff]

/-- Brak nowych wektorów własnych po dopełnieniu przy dodatniej skali. -/
theorem eigenspace_le_range_includeBound {e : ℝ} (he : 0 < e) (z : ℂ) :
    End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) z ≤ LinearMap.range includeBound := by
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨k, rfl⟩ := (pauliH_hilbert_hasEigenvalue_iff e z).mp
    (End.hasEigenvalue_of_hasEigenvector (x := x) ⟨hx, h0⟩)
  exact (eigenspace_support_one he k hx) ▸ single_mem_range_includeBound k (x k)

/-- Izometria między dwiema przestrzeniami własnymi to ograniczenie tej samej inkluzji. -/
def eigenTransfer {e : ℝ} (he : 0 < e) (z : ℂ) :
    (pauliH e).eigenspace z ≃ₗᵢ[ℂ] End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) z := by
  let L : (pauliH e).eigenspace z →ₗᵢ[ℂ] End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) z :=
    { toFun := fun v => ⟨includeBound v.val, (includeBound_mem_eigenspace_iff e z v.val).mpr
          v.property⟩
      map_add' := fun v w => Subtype.ext (map_add includeBound v.val w.val)
      map_smul' := fun c v => Subtype.ext (map_smul includeBound c v.val)
      norm_map' := fun _ => rfl }
  refine LinearIsometryEquiv.ofSurjective L fun x => ?_
  obtain ⟨v, hv⟩ := eigenspace_le_range_includeBound he z x.property
  have hm := (includeBound_mem_eigenspace_iff e z v).mp (hv.symm ▸ x.property)
  exact ⟨⟨v, hm⟩, Subtype.ext hv⟩

@[simp] theorem eigenTransfer_apply {e : ℝ} (he : 0 < e) (z : ℂ)
    (v : (pauliH e).eigenspace z) : (eigenTransfer he z v).val = includeBound v.val := rfl

/-- Przeniesienie bazowego izomorfizmu z iloczynem tensorowym. -/
def hilbertShellChart {e : ℝ} (he : 0 < e) (k : ℕ) :
    V k ⊗[ℂ] V k ≃ₗ[ℂ] End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) (energy e k : ℂ) :=
  (shellChart he k).trans (eigenTransfer he (energy e k : ℂ)).toLinearEquiv

theorem pauliH_hilbert_multiplicity {e : ℝ} (he : 0 < e) (k : ℕ) :
    finrank ℂ (End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) (energy e k : ℂ)) = (k + 1)^2 :=
  (eigenTransfer he (energy e k : ℂ)).toLinearEquiv.finrank_eq.symm.trans (multiplicity he k)

theorem pauliH_hilbert_eigenspace_finite {e : ℝ} (he : 0 < e) (k : ℕ) :
    FiniteDimensional ℂ (End.eigenspace (pauliH_hilbert e : End ℂ Hilbert) (energy e k : ℂ)) :=
  let chart := (hilbertShellChart he k).symm.trans (tensorBlockChart k)
  FiniteDimensional.of_injective chart.toLinearMap chart.injective

end SeedCore.V5.B6Hilbert
end

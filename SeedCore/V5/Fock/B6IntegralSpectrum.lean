import SeedCore.V5.Fock.B6SpectralTransfer
import SeedCore.V5.Hydrogen.B6HilbertContinuous

/-!
The integral itself is compact. Its zero is in the continuous spectrum.
All nonzero spectral subspaces are exactly the normalized matrix coefficients.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal


open Module

theorem integral_support {z : ℂ} {f : H}
    (hf : integralOperator f = z • f) (j : ℕ) (hj : (value j : ℂ) ≠ z) :
    transform.symm f j = 0 := by
  have he := diagonalize_integral (transform.symm f) j
  rw [transform.apply_symm_apply,hf,map_smul,lp.coeFn_smul,Pi.smul_apply] at he
  exact (smul_eq_zero.mp (show ((value j : ℂ) - z) • transform.symm f j = 0 from
    by rw [sub_smul,he,sub_self])).resolve_left (sub_ne_zero.mpr hj)

theorem integral_eigen_iff (z : ℂ) :
    End.HasEigenvalue (integralOperator : End ℂ H) z ↔ ∃ k, (value k : ℂ) = z := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h.exists_hasEigenvector
    by_contra hn
    have hz : transform.symm f = 0 :=
      lp.ext (funext fun j => integral_support hf.apply_eq_smul j (fun hj => hn ⟨j,hj⟩))
    exact hf.2 (transform.symm.injective (hz.trans (map_zero _).symm))
  rintro ⟨k,rfl⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : Block k)
  exact End.hasEigenvalue_of_hasEigenvector (x := shell k x)
    ⟨End.mem_eigenspace_iff.mpr (on_shell k x),
      fun hz => hx ((shell k).injective (hz.trans (map_zero _).symm))⟩

theorem integral_eigenspace (k : ℕ) :
    End.eigenspace (integralOperator : End ℂ H) (value k : ℂ) =
    LinearMap.range (shell k).toLinearMap := by
  ext f
  rw [End.mem_eigenspace_iff]
  constructor
  · intro he
    have hz : lp.single (E := Block) 2 k (transform.symm f k) = transform.symm f := by
      refine lp.ext (funext fun j => ?_)
      by_cases hj : j = k
      · subst j
        rw [lp.single_apply_self]
      rw [lp.single_apply_ne _ _ _ hj]
      exact (integral_support he j (fun hv => hj (value_inj (Complex.ofReal_injective hv)))).symm
    exact ⟨_,(transform_single k _).symm.trans ((congrArg transform hz).trans
      (transform.apply_symm_apply _))⟩
  rintro ⟨x,rfl⟩
  exact on_shell k x

theorem integral_multiplicity (k : ℕ) :
    Module.finrank ℂ (End.eigenspace (integralOperator : End ℂ H) (value k : ℂ)) = (k+1)^2 := by
  rw [integral_eigenspace,LinearMap.finrank_range_of_inj (shell k).injective]
  exact block_finrank k

theorem value_tendsto_zero : Tendsto (fun k => (value k : ℂ)) atTop (𝓝 0) := by
  have hh : Tendsto dim atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ))
      (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he := (tendsto_const_nhds (x := area)).div_atTop hh
  simpa only [Function.comp_def,value,Complex.ofReal_zero] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp he

theorem integral_spectrum :
    spectrum ℂ integralOperator = insert 0 (Set.range fun k => (value k : ℂ)) := by
  have h (k : ℕ) : (value k : ℂ) ∈ spectrum ℂ integralOperator := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact ((integral_eigen_iff _).mpr ⟨k,rfl⟩).mem_spectrum
  ext z
  constructor
  · intro hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    exact Or.inr ((integral_eigen_iff z).mp
      ((integral_compact.hasEigenvalue_iff_mem_spectrum h0).mpr hz))
  rintro (rfl | ⟨k,rfl⟩)
  · exact (spectrum.isClosed ℂ integralOperator).mem_of_tendsto
      value_tendsto_zero (Eventually.of_forall h)
  · exact h k

theorem integral_continuous_zero :
    Function.Injective integralOperator ∧ DenseRange integralOperator ∧
      ¬ Function.Surjective integralOperator ∧ (0 : ℂ) ∈ spectrum ℂ integralOperator := by
  have hinj : Function.Injective integralOperator := by
    have h : ¬ End.HasEigenvalue (integralOperator : End ℂ H) 0 := by
      rw [integral_eigen_iff]
      rintro ⟨k,hk⟩
      exact (value_pos k).ne' (Complex.ofReal_eq_zero.mp hk)
    rw [End.hasEigenvalue_iff, End.eigenspace_zero, not_ne_iff, LinearMap.ker_eq_bot] at h
    exact h
  have hz : (0 : ℂ) ∈ spectrum ℂ integralOperator := by rw [integral_spectrum]; exact Or.inl rfl
  refine ⟨hinj,?_,fun hs => (spectrum.zero_mem_iff ℂ).mp hz
      (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj,hs⟩),hz⟩
  refine Dense.mono ?_ (transform.surjective.denseRange.comp
    (pauliH_hilbert_denseRange (by norm_num : (0:ℝ) < 1)) transform.continuous)
  rintro _ ⟨x,rfl⟩
  refine ⟨((-1 / area^2 : ℝ) : ℂ) • integralOperator (transform x),?_⟩
  rw [map_smul,Function.comp_apply,pauli_equals_square]

end SeedCore.V5.B6Sphere

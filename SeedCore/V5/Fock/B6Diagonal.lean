import SeedCore.V5.Fock.B6IntegralOperator
import SeedCore.V5.Fock.B6Blocks
import SeedCore.V5.Hydrogen.B6HilbertBasis

/-!
The unitary change of Hilbert basis between SEED and the Fock sphere.
All functions in the spherical basis are explicit polynomials.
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


theorem value_inj : Function.Injective value := by
  intro k j he
  unfold value at he
  have hd := (div_eq_div_iff (dim_pos k).ne' (dim_pos j).ne').mp he
  have hh := (mul_left_cancel₀ area_pos.ne' hd).symm
  unfold dim at hh
  exact_mod_cast add_right_cancel hh

theorem on_shell (k : ℕ) (u : Block k) :
    integralOperator (shell k u) = (value k : ℂ) • shell k u :=
  integral_packet (scaled k u)

theorem shell_orthogonal {k j : ℕ} (h : k ≠ j) (u : Block k) (v : Block j) :
    inner ℂ (shell k u) (shell j v) = 0 := by
  have he := operator_selfadjoint (shell k u) (shell j v)
  rw [on_shell,on_shell,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (Complex.ofReal_injective.ne (value_inj.ne h))

def mode (i : StateIndex) : H := shell i.1 (EuclideanSpace.single i.2 1)

theorem mode_orthonormal : Orthonormal ℂ mode := by
  constructor
  · intro i
    rw [mode,(shell _).norm_map]
    exact EuclideanSpace.orthonormal_single.norm_eq_one _
  · rintro ⟨k,p⟩ ⟨j,q⟩ h
    by_cases he : k = j
    · subst j
      rw [mode,mode,(shell k).inner_map_map]
      exact EuclideanSpace.orthonormal_single.inner_eq_zero
        (fun hh => h (congrArg (Sigma.mk k) hh))
    exact shell_orthogonal he _ _

theorem shell_sum (k : ℕ) (x : Block k) :
    ∑ i : PairIndex k, x i • mode ⟨k,i⟩ = shell k x := by
  have ht := congrArg (shell k) ((EuclideanSpace.basisFun (PairIndex k) ℂ).sum_repr x)
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    mode] using ht

theorem mode_total : (Submodule.span ℂ (Set.range mode))ᗮ = ⊥ := by
  let W := Submodule.span ℂ (Set.range mode)
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine packet_induction (p := fun y => inner ℂ y x = 0)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_ ?_ ?_ x
  · intro k A
    obtain ⟨u,rfl⟩ := (scaled k).surjective A
    apply hx
    rw [← shell_def,← shell_sum]
    exact Submodule.sum_mem W fun i _ =>
      W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  · intro y z hy hz
    rw [inner_add_left,hy,hz,add_zero]
  · intro c y hy
    rw [inner_smul_left,hy,mul_zero]

def basis : HilbertBasis StateIndex ℂ H :=
  HilbertBasis.mkOfOrthogonalEqBot mode_orthonormal mode_total

@[simp] theorem basis_mode (i : StateIndex) : basis i = mode i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot mode_orthonormal mode_total) i

def transform : Hilbert ≃ₗᵢ[ℂ] H := eigenbasis.repr.trans basis.repr.symm

theorem transform_basis (i : StateIndex) : transform (shellVector i) = mode i := by
  change basis.repr.symm (eigenbasis.repr (shellVector i)) = _
  rw [← eigenbasis_apply, HilbertBasis.repr_self, HilbertBasis.repr_symm_single,basis_mode]

theorem transform_single (k : ℕ) (u : Block k) :
    transform (lp.single (E := Block) 2 k u) = shell k u := by
  let L : Block k →L[ℂ] Hilbert := lp.singleContinuousLinearMap ℂ Block 2 k
  have ht := congrArg (fun x => transform (L x))
    ((EuclideanSpace.basisFun (PairIndex k) ℂ).sum_repr u)
  have he (i : PairIndex k) : transform (L (EuclideanSpace.single i 1)) = mode ⟨k,i⟩ :=
    transform_basis ⟨k,i⟩
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,he,shell_sum] at ht
  exact ht.symm

theorem coefficients (f : H) (i : StateIndex) :
    inner ℂ (mode i) f = (transform.symm f) i.1 i.2 := by
  rw [← transform_basis,← shellVector_inner]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    transform.inner_map_map (shellVector i) (transform.symm f)

theorem diagonalize_integral (x : Hilbert) (k : ℕ) :
    transform.symm (integralOperator (transform x)) k = (value k : ℂ) • x k := by
  apply PiLp.ext
  intro i
  have he := operator_selfadjoint (mode ⟨k,i⟩) (transform x)
  rw [← coefficients _ ⟨k,i⟩]
  rw [← he,mode,on_shell,inner_smul_left,Complex.conj_ofReal]
  change _ * inner ℂ (mode ⟨k,i⟩) _ = _
  rw [coefficients,LinearIsometryEquiv.symm_apply_apply]
  rfl

end SeedCore.V5.B6Sphere

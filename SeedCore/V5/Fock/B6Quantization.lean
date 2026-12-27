import SeedCore.V5.Fock.B6Diagonal

/-!
Quantization is deduced from the integral equation itself. Continuity
of any pointwise solution, including at the removable pole, was already
proved from integrability of its rows.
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

variable {k : ℕ} {κ : ℝ} {f : S → ℂ}

theorem integral_equation (h : FockEquation κ f) :
    let F : C(S,ℂ) := ⟨f,h.continuous⟩
    includeC F = (κ : ℂ) • integralOperator (includeC F) := by
  intro F
  apply Lp.ext
  filter_upwards [ae_include F, Lp.coeFn_smul (κ : ℂ) (integralOperator (includeC F)),
    operator_ae (includeC F)] with u hu he hi
  rw [hu,he,Pi.smul_apply,hi,sphereIntegral_congr (ae_include F),smul_eq_mul,← Complex.real_smul]
  exact (h u).2

theorem support {x : Hilbert}
    (h : transform x = (κ : ℂ) • integralOperator (transform x)) (j : ℕ) :
    x j = 0 ∨ κ = (value j)⁻¹ := by
  have he := congrArg transform.symm h
  rw [transform.symm_apply_apply,map_smul] at he
  have hv := congrArg (fun y : Hilbert => y j) he
  change x j = (κ : ℂ) • _ at hv
  rw [diagonalize_integral,smul_smul] at hv
  by_cases hz : x j = 0
  · exact Or.inl hz
  have hc : (κ : ℂ) * (value j : ℂ) = 1 :=
    smul_left_injective ℂ hz (hv.symm.trans (one_smul ℂ _).symm)
  exact Or.inr (eq_inv_of_mul_eq_one_left (by exact_mod_cast hc))

theorem quantized (h : FockEquation κ f) (hn : f ≠ 0) : ∃! k : ℕ, κ = (value k)⁻¹ := by
  let F : C(S,ℂ) := ⟨f,h.continuous⟩
  let x := transform.symm (includeC F)
  have he : transform x = (κ : ℂ) • integralOperator (transform x) := by
    unfold x
    rw [transform.apply_symm_apply]
    exact integral_equation h
  have hx : ∃ k, x k ≠ 0 := by
    by_contra! hz
    have hh : x = 0 := lp.ext (funext hz)
    have hh' : includeC F = includeC 0 := by
      unfold x at hh
      rw [← transform.apply_symm_apply (includeC F),hh,map_zero,map_zero]
    exact hn (congrArg (fun A : C(S,ℂ) => (A : S → ℂ)) (include_inj hh'))
  obtain ⟨k,hk⟩ := hx
  have hc := (support he k).resolve_left hk
  exact ⟨k,hc,fun j hj => value_inj (inv_injective (hj.symm.trans hc))⟩

theorem fock_classification (k : ℕ) :
    FockEquation ((value k)⁻¹) f ↔ ∃! x : Block k, image x = f := by
  constructor
  · intro h
    let F : C(S,ℂ) := ⟨f,h.continuous⟩
    let x := transform.symm (includeC F)
    have he : transform x = (((value k)⁻¹ : ℝ) : ℂ) • integralOperator (transform x) := by
      unfold x
      rw [transform.apply_symm_apply]
      exact integral_equation h
    have ht : lp.single (E := Block) 2 k (x k) = x := by
      refine lp.ext (funext fun j => ?_)
      by_cases hj : j = k
      · subst j
        rw [lp.single_apply_self]
      rw [lp.single_apply_ne _ _ _ hj]
      exact ((support he j).resolve_right (fun hp =>
        hj (value_inj (inv_injective hp.symm)))).symm
    have hh : shell k (x k) = includeC F := by
      rw [← transform_single,ht]
      exact transform.apply_symm_apply _
    have hi : image (x k) = f := congrArg (fun A : C(S,ℂ) => (A : S → ℂ))
      (include_inj (show includeC (cw (scaled k (x k))) = includeC F from hh))
    exact ⟨x k,hi,fun y hy => image_inj k (hy.trans hi.symm)⟩
  rintro ⟨u,rfl,_⟩
  exact image_fock u

theorem equation_classification :
    FockEquation κ f ↔ f = 0 ∨
      ∃ k : ℕ, κ = (value k)⁻¹ ∧ ∃ x : Block k, x ≠ 0 ∧ image x = f := by
  constructor
  · intro h
    by_cases hz : f = 0
    · exact Or.inl hz
    obtain ⟨k,rfl,_⟩ := quantized h hz
    obtain ⟨x,rfl,_⟩ := (fock_classification k).mp h
    exact Or.inr ⟨k,rfl,x,image_nonzero.mp hz,rfl⟩
  rintro (rfl|⟨k,rfl,x,_,rfl⟩)
  · intro u
    unfold FockAt sphereIntegral sphereRow
    simp
  exact image_fock x

end SeedCore.V5.B6Sphere

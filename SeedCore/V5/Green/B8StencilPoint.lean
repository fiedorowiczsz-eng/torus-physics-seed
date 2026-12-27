import SeedCore.V5.Green.B8BinShift
import SeedCore.V5.Green.B8Translations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8PhysicalGreen

open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open SeedCore.V5.B8Riemann MeasureTheory Set Filter
open scoped Topology Real



open InnerProductSpace Laplacian

variable {h : ℝ} {f : X → ℝ}

theorem middle_value {g g' g'' : ℝ → ℝ}
    (h₁ : ∀ t, HasDerivAt g (g' t) t) (h₂ : ∀ t, HasDerivAt g' (g'' t) t)
    (hh : 0 < h) :
    ∃ t ∈ Ioo (-h) h, (2*g 0 - g h - g (-h))/h^2 = -g'' t := by
  let d := fun t => g t - g (t-h)
  let d' := fun t => g' t - g' (t-h)
  have hd (t : ℝ) : HasDerivAt d (d' t) t := by
    have hu := (h₁ (t-h)).comp t ((hasDerivAt_id' t).sub_const h)
    rw [mul_one] at hu
    exact (h₁ t).sub hu
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope d d' hh
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn (fun t _ => hd t)
  obtain ⟨t,ht,hu⟩ := exists_hasDerivAt_eq_slope g' g'' (sub_lt_self s hh)
    (continuous_iff_continuousAt.mpr fun t => (h₂ t).continuousAt).continuousOn (fun t _ => h₂ t)
  refine ⟨t,⟨by linarith [hs.1,ht.1],ht.2.trans hs.2⟩,?_⟩
  rw [hu,show s-(s-h) = h by ring]
  change _ = -(d' s / h)
  rw [he]
  simp only [d,sub_self,zero_sub,sub_zero]
  ring

abbrev unit (i : Fin 3) : X := EuclideanSpace.basisFun (Fin 3) ℝ i

theorem axis_position (h : ℝ) (i : Fin 3) : position h (axis i) = h • unit i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [position,axis,unit,EuclideanSpace.basisFun_apply]
  · simp [position,axis,unit,EuclideanSpace.basisFun_apply,hj]

def second (f : X → ℝ) (i : Fin 3) (x : X) :=
  fderiv ℝ (fderiv ℝ f) x (unit i) (unit i)

theorem second_continuous (hf : ContDiff ℝ 2 f) (i : Fin 3) : Continuous (second f i) := by
  have hd : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by simp)).continuous
  exact (hd.clm_apply continuous_const).clm_apply continuous_const

theorem term_realized (hf : ContDiff ℝ 2 f) (x : X) (i : Fin 3) (hh : 0 < h) :
    ∃ y : X, dist y x < h ∧ term h f x i = -second f i y := by
  let u := unit i
  let a := fun t : ℝ => x + t • u
  let g := f ∘ a
  let g' := fun t => fderiv ℝ f (a t) u
  have ha (t : ℝ) : HasDerivAt a u t := by
    simpa only [a,one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
  have h₁ (t : ℝ) : HasDerivAt g (g' t) t :=
    (hf.differentiable (by norm_num) (a t)).hasFDerivAt.comp_hasDerivAt t (ha t)
  have h₂ (t : ℝ) : HasDerivAt g' (second f i (a t)) t := by
    have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) (a t)).hasFDerivAt.comp_hasDerivAt t (ha t)
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t hd
  obtain ⟨s,hs,he⟩ := middle_value h₁ h₂ hh
  refine ⟨a s,?_,?_⟩
  · rw [dist_eq_norm,show a s - x = s • u by unfold a; abel,norm_smul,
      show ‖u‖ = 1 from (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i,mul_one,Real.norm_eq_abs]
    exact abs_lt.mpr hs
  · simpa only [g,a,Function.comp_apply,zero_smul,add_zero,neg_smul,← sub_eq_add_neg,
      term,axis_position,u] using he

theorem second_sum (f : X → ℝ) (x : X) : ∑ i, second f i x = Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  rfl

end SeedCore.V5.B8PhysicalGreen

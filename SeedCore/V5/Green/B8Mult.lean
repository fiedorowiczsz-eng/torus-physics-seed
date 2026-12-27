import SeedCore.V5.Green.B8GreenWeak
import Mathlib.Analysis.Normed.Group.Tannery

/-!
Deriving bounds on operators on the whole Hilbert space of the torus.
Test vectors in the norm lower bound are single Fourier modes.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Multiplier

open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell (radiusSq)
open B8Green MeasureTheory UnitAddTorus Filter Topology Real

local instance measure_B8Mult : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Mult : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev H := lp (fun _ : Wave => ℂ) 2
abbrev Op := KernelSpace →L[ℂ] KernelSpace

def F : KernelSpace ≃ₗᵢ[ℂ] H := mFourierBasis.repr

def Symbol (T : Op) (a : Wave → ℝ) : Prop :=
  ∀ (u : KernelSpace) (k : Wave), F (T u) k = (a k:ℂ) * F u k

theorem mono {u v : H} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ k, ‖v k‖ ≤ C * ‖u k‖) : ‖v‖ ≤ C * ‖u‖ := by
  calc
    ‖v‖ ≤ ‖C • u‖ := lp.norm_mono (by simp) fun k => by
      change ‖v k‖ ≤ ‖C • u k‖
      rw [norm_smul,Real.norm_of_nonneg hc]
      exact h k
    _ = _ := by rw [norm_smul,Real.norm_of_nonneg hc]

variable {T S : Op} {a b : Wave → ℝ} {C : ℝ}

theorem diagonal_exists (hc : 0 ≤ C) (h : ∀ k, |a k| ≤ C) :
    ∃ T : Op, Symbol T a := by
  have hn (k : Wave) (z : ℂ) : ‖(a k:ℂ) * z‖ ≤ C * ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)
  have hm (x : H) : Memℓp (fun k => (a k:ℂ) * x k) 2 := by
    refine ((lp.memℓp x).const_smul C).mono' fun k => ?_
    change ‖(a k:ℂ) * x k‖ ≤ ‖C • x k‖
    rw [norm_smul,Real.norm_of_nonneg hc]
    exact hn k _
  let M : H →ₗ[ℂ] H :=
    { toFun := fun x => ⟨fun k => (a k:ℂ) * x k, hm x⟩
      map_add' := fun x y => lp.ext (funext fun k => mul_add _ (x k) (y k))
      map_smul' := fun c x => lp.ext (funext fun k => mul_left_comm _ c (x k)) }
  let D := M.mkContinuous C fun x => mono (v := M x) hc fun k => hn k _
  refine ⟨F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.comp F.toContinuousLinearEquiv.toContinuousLinearMap),?_⟩
  intro u k
  change F (F.symm (D (F u))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem Symbol.unique (h : Symbol T a) (g : Symbol S a) : T = S := by
  apply ContinuousLinearMap.ext
  intro u
  exact F.injective (lp.ext (funext fun k => (h u k).trans (g u k).symm))

theorem Symbol.sub (h : Symbol T a) (g : Symbol S b) : Symbol (T-S) (fun k => a k - b k) := by
  intro u k
  rw [sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,h,g,
    Complex.ofReal_sub,sub_mul]

theorem Symbol.mul (h : Symbol T a) (c : ℝ) : Symbol ((c:ℂ) • T) (fun k => c * a k) := by
  intro u k
  rw [smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    h,Complex.ofReal_mul,smul_eq_mul,mul_assoc]

theorem Symbol.bound (h : Symbol T a) (hc : 0 ≤ C) (ha : ∀ k, |a k| ≤ C) : ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro u
  rw [← F.norm_map (T u),← F.norm_map u]
  refine mono hc (fun k => ?_)
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)

theorem Symbol.below (h : Symbol T a) (k : Wave) : |a k| ≤ ‖T‖ := by
  let v : H := lp.single 2 k 1
  let u := F.symm v
  have he : F u = v := F.apply_symm_apply v
  have hk : F u k = 1 := by rw [he]; exact lp.single_apply_self ..
  have hu : ‖u‖ = 1 := by
    rw [← F.norm_map,he]
    simp [v,lp.norm_single (by norm_num : (0:ENNReal) < 2)]
  have hg := (lp.norm_apply_le_norm (by simp : (2:ENNReal) ≠ 0) (F (T u)) k)
  rw [h,hk,mul_one,Complex.norm_real,Real.norm_eq_abs,F.norm_map] at hg
  exact hg.trans ((T.le_opNorm u).trans_eq (by rw [hu,mul_one]))

theorem parseval (u : KernelSpace) : HasSum (fun k => ‖F u k‖^2) (‖u‖^2) := by
  simpa only [F,HilbertBasis.repr_apply_apply] using mFourierBasis.hasSum_norm_inner_sq u

end SeedCore.V5.B8Multiplier

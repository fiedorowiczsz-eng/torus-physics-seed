import SeedCore.V5.Monopole.B3FluxSphere
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Trójwymiarowa zmiana zmiennych

Obszar parametrów jest otwarty. Wyznacznik i objętość obrazu pozwolą usunąć
szew i oś polarną bez wyboru nieciągłej gałęzi azymutu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Wyznacznik liniowego endomorfizmu jako iloczyn mieszany jego kolumn. -/
theorem det_linear (L : Space →L[ℝ] Space) :
    L.det = det3 (L (axis 0)) (L (axis 1)) (L (axis 2)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change L.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have entry (i j : Fin 3) : (LinearMap.toMatrix b b L.toLinearMap) i j = L (axis j) i := by
    rw [LinearMap.toMatrix_apply, show b j = axis j from EuclideanSpace.basisFun_apply _ _ _]
    rfl
  simp only [entry]
  simp [det3, adjCross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem det3_smul (v w z : Space) (r : ℝ) :
    det3 v (r • w) (r • z) = r ^ 2 * det3 v w z := by
  simp [det3, adjCross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

namespace Polar

def coord (p : Space) : Space := p 0 • sphere (p 1) (p 2)

def box : Set Space := {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 π ∧ p 2 ∈ Set.Ioo 0 (2 * π)}

theorem differentiable_coord : Differentiable ℝ coord := by
  rw [differentiable_piLp]
  intro i
  have hp (j : Fin 3) : Differentiable ℝ (fun p : Space => p j) :=
    fun p => (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p j).differentiableAt
  fin_cases i <;> simp [coord, sphere] <;> fun_prop

theorem measurableSet_box : MeasurableSet box := by
  have hc (i : Fin 3) : Continuous (fun p : Space => p i) := PiLp.continuous_apply _ _ _
  exact (measurableSet_Ioo.preimage (hc 0).measurable).inter
    ((measurableSet_Ioo.preimage (hc 1).measurable).inter
      (measurableSet_Ioo.preimage (hc 2).measurable))

theorem norm_coord {p : Space} (hp : p ∈ box) : ‖coord p‖ = p 0 :=
  norm_radial_sphere hp.1.1.le _ _

theorem image_subset_ball : coord '' box ⊆ Metric.ball (0 : Space) 1 := by
  rintro _ ⟨p, hp, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, norm_coord hp]
  exact hp.1.2

theorem injOn_coord : Set.InjOn coord box := by
  intro p hp q hq he
  have hr : p 0 = q 0 := by rw [← norm_coord hp, ← norm_coord hq, he]
  have hs : sphere (p 1) (p 2) = sphere (q 1) (q 2) := by
    unfold coord at he
    rw [← hr] at he
    exact smul_right_injective Space hp.1.1.ne' he
  have hc : cos (p 1) = cos (q 1) := congrArg (fun v : Space => v 2) hs
  have ht := Real.injOn_cos (Set.Ioo_subset_Icc_self hp.2.1)
    (Set.Ioo_subset_Icc_self hq.2.1) hc
  rw [← ht] at hs
  have hn := (Real.sin_pos_of_mem_Ioo hp.2.1).ne'
  have hx : cos (p 2) = cos (q 2) := mul_left_cancel₀ hn (congrArg (fun v : Space => v 0) hs)
  have hy : sin (p 2) = sin (q 2) := mul_left_cancel₀ hn (congrArg (fun v : Space => v 1) hs)
  have hz : p 2 - q 2 = 0 := by
    apply (cos_eq_one_iff_of_lt_of_lt (by linarith [hp.2.2.1, hq.2.2.2])
      (by linarith [hp.2.2.2, hq.2.2.1])).mp
    rw [cos_sub, hx, hy]
    nlinarith [sin_sq_add_cos_sq (q 2)]
  ext i
  fin_cases i
  · exact hr
  · exact ht
  · exact sub_eq_zero.mp hz

private theorem column (p v : Space) (i : Fin 3)
    (h : HasDerivAt (fun t : ℝ => coord (p + t • axis i)) v 0) :
    fderiv ℝ coord p (axis i) = v := by
  have ht := (((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add p)
  have hd := (differentiable_coord _).hasFDerivAt.comp_hasDerivAt 0 ht
  simpa using hd.unique h

theorem column_r (p : Space) : fderiv ℝ coord p (axis 0) = sphere (p 1) (p 2) := by
  apply column
  simpa [coord, axis, EuclideanSpace.single] using
    (((hasDerivAt_id' (0 : ℝ)).const_add (p 0)).smul_const (sphere (p 1) (p 2)))

theorem column_theta (p : Space) :
    fderiv ℝ coord p (axis 1) = p 0 • thetaVec (p 1) (p 2) := by
  apply column
  have ht := (sphere_hasDerivAt_theta (p 1 + 0) (p 2)).scomp (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).const_add (p 1))
  simpa [coord, axis, EuclideanSpace.single, Function.comp_def] using! ht.const_smul (p 0)

theorem column_phi (p : Space) :
    fderiv ℝ coord p (axis 2) = p 0 • phiVec (p 1) (p 2) := by
  apply column
  have ht := (sphere_hasDerivAt_phi (p 1) (p 2 + 0)).scomp (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).const_add (p 2))
  simpa [coord, axis, EuclideanSpace.single, Function.comp_def] using! ht.const_smul (p 0)

theorem jacobian (p : Space) :
    (fderiv ℝ coord p).det = p 0 ^ 2 * sin (p 1) := by
  rw [det_linear, column_r, column_theta, column_phi, det3_smul, det3_sphere]

theorem integral_image (f : Space → ℝ) :
    (∫ x in coord '' box, f x) =
      ∫ p in box, p 0 ^ 2 * sin (p 1) * f (coord p) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_box
    (fun p _ => (differentiable_coord p).hasFDerivAt.hasFDerivWithinAt) injOn_coord]
  apply setIntegral_congr_fun measurableSet_box
  intro p hp
  dsimp only
  rw [jacobian, abs_of_nonneg (mul_nonneg (sq_nonneg _)
    (sin_pos_of_mem_Ioo hp.2.1).le), smul_eq_mul]

end Polar
end SeedCore.V5.B3Flux

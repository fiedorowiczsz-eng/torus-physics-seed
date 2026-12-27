import SeedCore.V5.Fock.B6FockDerivative
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# B6.3. Jakobian stożka

Promień jest niezależny od współrzędnych pędu. Zmiana ramki ortonormalnej
pozwala użyć twierdzenia o zmianie zmiennych dla endomorfizmów ℝ⁴.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric WithLp
open scoped RealInnerProductSpace

abbrev W := WithLp 2 (ℝ × P)

theorem finrank_W : Module.finrank ℝ W = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × P)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, finrank_euclideanSpace_fin]

def frame : W ≃ₗᵢ[ℝ] V :=
  ((stdOrthonormalBasis ℝ W).reindex (finCongr finrank_W)).repr

/-- Blok diagonalny (1, c, c, c). -/
def stretch (c : ℝ) : W →ₗ[ℝ] W :=
  let e := (WithLp.linearEquiv 2 ℝ (ℝ × P)).symm
  e.toLinearMap ∘ₗ (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    (c • (LinearMap.id : P →ₗ[ℝ] P))) ∘ₗ e.symm.toLinearMap

theorem stretch_apply (c : ℝ) (x : W) : stretch c x = toLp 2 (x.fst, c • x.snd) := rfl

theorem det_stretch (c : ℝ) : (stretch c).det = c ^ 3 := by
  dsimp only [stretch]
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id, one_mul, mul_one, finrank_euclideanSpace_fin]

/-- Wystarczy znać długości obrazów wszystkich wektorów. -/
theorem det_of_stretched_norm (L : W →ₗ[ℝ] W) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, ‖L v‖ ^ 2 = v.fst ^ 2 + c ^ 2 * ‖v.snd‖ ^ 2) :
    |L.det| = c ^ 3 := by
  let U : W →ₗᵢ[ℝ] W :=
    { toLinearMap := L ∘ₗ stretch c⁻¹
      norm_map' := by
        intro v
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖L (stretch c⁻¹ v)‖ ^ 2 = ‖v‖ ^ 2
        rw [h]
        change v.fst ^ 2 + c ^ 2 * ‖c⁻¹ • v.snd‖ ^ 2 = ‖v‖ ^ 2
        rw [prod_norm_sq_eq_of_L2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          Real.norm_eq_abs, sq_abs, inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_pos hc 2).ne', one_mul] }
  have he : L = U.toLinearMap ∘ₗ stretch c := by
    refine LinearMap.ext (fun v => ?_)
    exact congrArg (fun w : P => L (toLp 2 (v.fst, w))) (inv_smul_smul₀ hc.ne' v.snd).symm
  rw [he, LinearMap.det_comp, abs_mul, det_stretch, abs_of_pos (pow_pos hc 3),
    ← LinearMap.normDet_eq_abs_det, LinearIsometry.normDet_eq_one, one_mul]

/-- Promień jest pierwszą współrzędną iloczynu. -/
def cone (a : ℝ) (x : W) : W := frame.symm (x.fst • forward a x.snd)

theorem norm_radial_sub_sq {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (s r : ℝ) :
    ‖s • u - r • v‖ ^ 2 = (s - r) ^ 2 + s * r * ‖u - v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

variable {a : ℝ} (ha : 0 < a)
include ha

theorem differentiable_cone : Differentiable ℝ (cone a) := by
  have hf : Differentiable ℝ (fun x : W => x.fst) :=
    (WithLp.fstL 2 ℝ ℝ P).differentiable
  have hg : Differentiable ℝ (fun x : W => x.snd) :=
    (WithLp.sndL 2 ℝ ℝ P).differentiable
  exact frame.symm.toContinuousLinearEquiv.differentiable.comp
    (hf.smul ((differentiable_forward ha).comp hg))

theorem cone_distance (x y : W) :
    ‖cone a x - cone a y‖ ^ 2 =
      (x.fst - y.fst) ^ 2 + x.fst * y.fst *
      (scale a x.snd * scale a y.snd * ‖x.snd - y.snd‖ ^ 2) := by
  rw [cone, cone, ← map_sub, LinearIsometryEquiv.norm_map,
    norm_radial_sub_sq (norm_forward ha _) (norm_forward ha _), chord_factor ha]

theorem norm_fderiv_cone_sq (x v : W) :
    ‖fderiv ℝ (cone a) x v‖ ^ 2 =
      v.fst ^ 2 + (x.fst * scale a x.snd) ^ 2 * ‖v.snd‖ ^ 2 := by
  have hs : Continuous (fun t : ℝ => scale a (x.snd + t • v.snd)) :=
    (continuous_scale ha).comp (by fun_prop)
  have h := norm_fderiv_sq_of_secant (differentiable_cone ha x) v
    (fun t => v.fst ^ 2 + (x.fst + t * v.fst) * x.fst *
      (scale a (x.snd + t • v.snd) * scale a x.snd * ‖v.snd‖ ^ 2))
    (continuous_const.add (((continuous_const.add (continuous_id.mul continuous_const)).mul
      continuous_const).mul ((hs.mul continuous_const).mul continuous_const))) (by
      intro t
      rw [cone_distance ha, add_fst, smul_fst, smul_eq_mul, add_snd, smul_snd,
        add_sub_cancel_left, add_sub_cancel_left, norm_smul, mul_pow _ ‖v.snd‖, Real.norm_eq_abs,
        sq_abs]
      ring)
  rw [h, zero_mul, zero_smul, add_zero, add_zero]
  ring

theorem cone_jacobian (x : W) (hx : 0 < x.fst) :
    |(fderiv ℝ (cone a) x).det| = x.fst ^ 3 * J a x.snd := by
  rw [J, ← mul_pow]
  exact det_of_stretched_norm _ (mul_pos hx (scale_pos ha _)) (norm_fderiv_cone_sq ha x)

theorem norm_cone {x : W} (hx : 0 < x.fst) : ‖cone a x‖ = x.fst := by
  rw [cone, LinearIsometryEquiv.norm_map, norm_smul, norm_forward ha,
    Real.norm_eq_abs, abs_of_pos hx, mul_one]

theorem cone_injOn : InjOn (cone a) {x : W | 0 < x.fst} := by
  intro x hx y hy h
  change 0 < x.fst at hx
  change 0 < y.fst at hy
  have h1 : x.fst = y.fst := by rw [← norm_cone ha hx, h, norm_cone ha hy]
  have h2 : x.snd = y.snd := by
    apply chart_injective ha
    apply Subtype.ext
    have e := frame.symm.injective h
    rw [h1] at e
    exact smul_right_injective V (ne_of_gt hy) e
  exact congrArg (toLp 2) (Prod.ext (x := x.ofLp) (y := y.ofLp) h1 h2)

end SeedCore.V5.B6Fock

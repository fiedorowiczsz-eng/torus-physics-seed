import SeedCore.V5.Monopole.B3FluxAlgebra

/-!
# Zmiana modułu Higgsa

Mnożenie pola przez m(‖Φ‖²) zachowuje koneksję. Oszacowania pochodnej
kowariantnej i dywergencji korzystają z lokalnych granic na m i m'.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Zmiana wyłącznie amplitudy pola. -/
def weighted (p : SpatialFields) (m : ℝ → ℝ) : SpatialFields :=
  ⟨p.gauge, fun x => m (‖p.higgs x‖ ^ 2) • p.higgs x⟩

variable {p : SpatialFields} {m : ℝ → ℝ}

theorem weighted_regular (hp : RegularFields p) (hm : ContDiff ℝ 1 m) :
    RegularFields (weighted p m) :=
  ⟨hp.1, (hm.comp (hp.2.norm_sq ℝ)).smul hp.2⟩

theorem weighted_magnetic (p : SpatialFields) (m : ℝ → ℝ) (i : Fin 3) (x : Space) :
    spatialMagnetic (weighted p m) i x = spatialMagnetic p i x := rfl

theorem weighted_current (p : SpatialFields) (m : ℝ → ℝ) (i : Fin 3) (x : Space) :
    spatialCurrent (weighted p m) i x = m (‖p.higgs x‖ ^ 2) * spatialCurrent p i x :=
  real_inner_smul_right _ _ _

theorem axis_norm_sq {f : Space → Space} (hf : ContDiff ℝ 1 f) (i : Fin 3) (x : Space) :
    axisDeriv i (fun y => ‖f y‖ ^ 2) x = 2 * ⟪f x, axisDeriv i f x⟫ := by
  have hd := (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.comp x
    (hf.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ ((fun z : Space => ‖z‖ ^ 2) ∘ f) x (axis i) = _
  rw [hd.fderiv]
  simp [axisDeriv, two_smul, two_mul]

theorem axis_higgs_norm_sq (hp : RegularFields p) (i : Fin 3) (x : Space) :
    axisDeriv i (fun y => ‖p.higgs y‖ ^ 2) x = 2 * ⟪p.higgs x, spatialGradient p i x⟫ := by
  rw [axis_norm_sq hp.2, spatialGradient, inner_sub_right, inner_cross_self, sub_zero]

private theorem weighted_multiplier_deriv (hp : RegularFields p) (hm : ContDiff ℝ 1 m)
    (i : Fin 3) (x : Space) :
    axisDeriv i (fun y => m (‖p.higgs y‖ ^ 2)) x =
      deriv m (‖p.higgs x‖ ^ 2) * (2 * ⟪p.higgs x, spatialGradient p i x⟫) := by
  have hd := (hm.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
    ((hp.2.norm_sq ℝ).differentiable one_ne_zero x).hasFDerivAt
  rw [← axis_higgs_norm_sq hp]
  change fderiv ℝ (m ∘ fun y => ‖p.higgs y‖ ^ 2) x (axis i) = _
  rw [hd.fderiv]
  rfl

private theorem weighted_axis (hp : RegularFields p) (hm : ContDiff ℝ 1 m)
    (i : Fin 3) (x : Space) :
    axisDeriv i (weighted p m).higgs x =
      m (‖p.higgs x‖ ^ 2) • axisDeriv i p.higgs x +
        (deriv m (‖p.higgs x‖ ^ 2) * (2 * ⟪p.higgs x, spatialGradient p i x⟫)) • p.higgs x := by
  have hd := ((hm.comp (hp.2.norm_sq ℝ)).differentiable one_ne_zero x).hasFDerivAt.fun_smul
    (hp.2.differentiable one_ne_zero x).hasFDerivAt
  rw [← weighted_multiplier_deriv hp hm]
  change fderiv ℝ (fun y => (m ∘ (fun z => ‖p.higgs z‖ ^ 2)) y • p.higgs y) x (axis i) = _
  rw [hd.fderiv]
  rfl

theorem weighted_gradient (hp : RegularFields p) (hm : ContDiff ℝ 1 m)
    (i : Fin 3) (x : Space) :
    spatialGradient (weighted p m) i x =
      m (‖p.higgs x‖ ^ 2) • spatialGradient p i x +
        (deriv m (‖p.higgs x‖ ^ 2) * (2 * ⟪p.higgs x, spatialGradient p i x⟫)) • p.higgs x := by
  rw [spatialGradient, weighted_axis hp hm, spatialGradient]
  simp only [weighted, adjCross_smul_right, smul_sub]
  abel

theorem weighted_gradient_bound (hp : RegularFields p) (hm : ContDiff ℝ 1 m)
    {x : Space} (hx : ‖p.higgs x‖ ≤ 2) {L : ℝ} (hL : 0 ≤ L)
    (hb : |m (‖p.higgs x‖ ^ 2)| ≤ L ∧ |deriv m (‖p.higgs x‖ ^ 2)| ≤ L)
    (i : Fin 3) :
    ‖spatialGradient (weighted p m) i x‖ ≤ (9 * L) * ‖spatialGradient p i x‖ := by
  have hu := (abs_real_inner_le_norm (p.higgs x) (spatialGradient p i x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rw [weighted_gradient hp hm]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ L * ‖spatialGradient p i x‖ + L * (2 * (2 * ‖spatialGradient p i x‖)) * 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _))
        (mul_le_mul (mul_le_mul hb.2 (mul_le_mul_of_nonneg_left hu (by norm_num))
          (by positivity) hL) hx (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem spatialMass_nonnegative (p : SpatialFields) (x : Space) : 0 ≤ spatialMass p x := by
  unfold spatialMass
  positivity

theorem gradient_sq_le_mass (p : SpatialFields) (i : Fin 3) (x : Space) :
    ‖spatialGradient p i x‖ ^ 2 ≤ 8 * π * spatialMass p x := by
  let f (j : Fin 3) := ‖spatialMagnetic p j x‖ ^ 2 + ‖spatialGradient p j x‖ ^ 2
  calc
    _ ≤ f i := le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ ∑ j : Fin 3, f j := Finset.single_le_sum (f := f)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ _)
    _ = _ := by
      unfold f spatialMass
      field_simp
      ring

/-- Oszacowanie dywergencji wynika z tożsamości Bianchiego zawartej
w `spatialCurrent_divergence`. Nie występują tu zwykłe pochodne kierunku. -/
theorem weighted_div_bound (hp : RegularFields p) (hm : ContDiff ℝ 1 m)
    {x : Space} (hx : ‖p.higgs x‖ ≤ 2) {L : ℝ} (hL : 0 ≤ L)
    (hb : |m (‖p.higgs x‖ ^ 2)| ≤ L ∧ |deriv m (‖p.higgs x‖ ^ 2)| ≤ L) :
    |cartesianDiv (spatialCurrent (weighted p m)) x| ≤ (9 * L * (4 * π)) * spatialMass p x := by
  rw [cartesianDiv, spatialCurrent_divergence (weighted_regular hp hm)]
  calc
    _ ≤ ∑ i : Fin 3, |⟪spatialMagnetic (weighted p m) i x,
        spatialGradient (weighted p m) i x⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, (9 * L / 2) *
        (‖spatialMagnetic p i x‖ ^ 2 + ‖spatialGradient p i x‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [weighted_magnetic]
      apply (abs_real_inner_le_norm _ _).trans
      apply (mul_le_mul_of_nonneg_left (weighted_gradient_bound hp hm hx hL hb i)
        (norm_nonneg _)).trans
      linarith [mul_nonneg hL (sq_nonneg (‖spatialMagnetic p i x‖ - ‖spatialGradient p i x‖))]
    _ = _ := by
      rw [← Finset.mul_sum, spatialMass]
      field_simp

end SeedCore.V5.B3Flux

import SeedCore.V5.Monopole.B3FluxIdentity

/-!
# Objętościowa postać całki stopnia

Dla pola klasy C² dywergencja prądu stopnia to trzykrotność jakobianu.
Na obszarze, gdzie wartości leżą na sferze, trzy pochodne są styczne
do wspólnej płaszczyzny i ten jakobian znika.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Jakobian w standardowej bazie przestrzeni SEED. -/
def jacobian3 (f : Space → Space) (x : Space) : ℝ :=
  det3 (axisDeriv 0 f x) (axisDeriv 1 f x) (axisDeriv 2 f x)

theorem jacobian3_continuous {f : Space → Space} (hf : ContDiff ℝ 1 f) :
    Continuous (jacobian3 f) := by
  have hc (i : Fin 3) : Continuous (axisDeriv i f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  unfold jacobian3
  simp only [det3_coords]
  fun_prop

private theorem det3_orthogonal {n a b c : Space} (hn : ‖n‖ = 1)
    (ha : ⟪n, a⟫ = 0) (hb : ⟪n, b⟫ = 0) (hc : ⟪n, c⟫ = 0) : det3 a b c = 0 := by
  have he : ‖n‖ ^ 2 * det3 a b c = ⟪n, a⟫ * det3 n b c + ⟪n, b⟫ * det3 n c a +
      ⟪n, c⟫ * det3 n a b := by
    simp [det3_coords, space_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simpa only [hn, one_pow, one_mul, ha, hb, hc, zero_mul, zero_add] using he

theorem jacobian3_zero_of_unit {f : Space → Space} (hf : ContDiff ℝ 1 f)
    {x : Space} (hu : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) : jacobian3 f x = 0 := by
  have ho (i : Fin 3) : ⟪f x, axisDeriv i f x⟫ = 0 := by
    have hc : (fun y => ‖f y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hu] with y hy
      rw [hy, one_pow]
    have he := axis_norm_sq hf i x
    unfold axisDeriv at he ⊢
    rw [hc.fderiv_eq] at he
    simp only [fderiv_const_apply, zero_apply] at he
    linarith
  exact det3_orthogonal hu.self_of_nhds (ho 0) (ho 1) (ho 2)

private def crossLinear : Space →L[ℝ] Space →L[ℝ] Space :=
  let b := LinearMap.mk₂ ℝ adjCross
    (by intro x y z; ext i; fin_cases i <;> simp [adjCross] <;> ring)
    (by intro c x y; ext i; fin_cases i <;> simp [adjCross] <;> ring)
    (by intro x y z; ext i; fin_cases i <;> simp [adjCross] <;> ring)
    (by intro c x y; exact adjCross_smul_right x y c)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

private theorem axis_c1 {f : Space → Space} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (axisDeriv i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem degreeCurrent_contDiff {f : Space → Space} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (degreeCurrent f i) :=
  ((crossLinear.contDiff.comp (axis_c1 hf (cyclicNext i))).clm_apply
    (axis_c1 hf (cyclicPrev i))).inner ℝ (hf.of_le (by norm_num))

private theorem axis_det3 {f g h : Space → Space} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (i : Fin 3) (x : Space) :
    axisDeriv i (fun y => det3 (f y) (g y) (h y)) x =
      det3 (axisDeriv i f x) (g x) (h x) + det3 (f x) (g x) (axisDeriv i h x) +
        det3 (f x) (axisDeriv i g x) (h x) := by
  have hd := ((crossLinear.hasFDerivAt (x := g x)).comp x
    (hg.differentiable one_ne_zero x).hasFDerivAt).clm_apply
      (hh.differentiable one_ne_zero x).hasFDerivAt
  have he := hd.inner ℝ (hf.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (fun y => ⟪(crossLinear ∘ g) y (h y), f y⟫) x (axis i) = _
  rw [he.fderiv]
  change ⟪adjCross (g x) (h x), axisDeriv i f x⟫ +
    ⟪adjCross (g x) (axisDeriv i h x) + adjCross (axisDeriv i g x) (h x), f x⟫ = _
  rw [inner_add_left, ← add_assoc]
  rfl

private theorem mixed {f : Space → Space} (hf : ContDiff ℝ 2 f) (x : Space) (i j : Fin 3) :
    axisDeriv i (axisDeriv j f) x = axisDeriv j (axisDeriv i f) x := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have he (u v : Fin 3) :
      axisDeriv u (axisDeriv v f) x = fderiv ℝ (fderiv ℝ f) x (axis u) (axis v) := by
    unfold axisDeriv
    rw [fderiv_clm_apply hd (differentiableAt_const (axis v))]
    simp
  rw [he, he]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (axis i) (axis j)

private theorem cancel_mixed (n a b c ab ac bc : Space) :
    det3 a b c + det3 n b ac + det3 n ab c +
    (det3 b c a + det3 n c ab + det3 n bc a) +
    (det3 c a b + det3 n a bc + det3 n ac b) = 3 * det3 a b c := by
  have hs (u v w : Space) : det3 u v w = -det3 u w v := by simp [det3_coords]; ring
  have hr (u v w : Space) : det3 v w u = det3 u v w := by simp [det3_coords]; ring
  rw [hr a b c, ← hr c a b, hs n c ab, hs n a bc, hs n ac b]
  ring

/-- Symetria pochodnych mieszanych usuwa wszystkie wyrazy drugiego rzędu. -/
theorem degreeCurrent_div {f : Space → Space} (hf : ContDiff ℝ 2 f) (x : Space) :
    cartesianDiv (degreeCurrent f) x = 3 * jacobian3 f x := by
  have hd : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  rw [cartesianDiv, Fin.sum_univ_three]
  change axisDeriv 0 (fun y => det3 (f y) (axisDeriv 1 f y) (axisDeriv 2 f y)) x +
    axisDeriv 1 (fun y => det3 (f y) (axisDeriv 2 f y) (axisDeriv 0 f y)) x +
    axisDeriv 2 (fun y => det3 (f y) (axisDeriv 0 f y) (axisDeriv 1 f y)) x = _
  rw [axis_det3 hd (axis_c1 hf 1) (axis_c1 hf 2), axis_det3 hd (axis_c1 hf 2) (axis_c1 hf 0),
    axis_det3 hd (axis_c1 hf 0) (axis_c1 hf 1), mixed hf x 1 0, mixed hf x 2 0, mixed hf x 2 1]
  exact cancel_mixed _ _ _ _ _ _ _

theorem degree_gauss_C2 {f : Space → Space} (hf : ContDiff ℝ 2 f) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in Metric.ball (0 : Space) R, 3 * jacobian3 f x) = sphereCurrent (degreeCurrent f) R := by
  simpa only [degreeCurrent_div hf] using gauss_ball (degreeCurrent_contDiff hf) hR

end SeedCore.V5.B3Flux

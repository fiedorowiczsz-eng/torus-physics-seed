import SeedCore.V5.Monopole.B3FluxHedgehog

/-!
# Dokładny strumień dla rodziny z przeskalowaną koneksją

Zmiana A → c A wpływa inaczej na składnik liniowy krzywizny niż na komutator.
Zachowujemy więc pełną poprawkę c(1−c). Na tej drodze nie korzystamy z żadnej
wartości granicznej strumienia monopola.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace
open SeedCore.L5_BPSProfiles SeedCore.L5_BPSTail
open SeedCore.L5_UnifiedEYMHPlebanski SeedCore.L5_BPSIntegralAndRNAsymptotics

/-- Część iloczynowa w krzywiźnie przed znakiem minus. -/
def commutatorPart (i : Fin 3) (x : Space) :=
  adjCross (connectionVector (cyclicNext i) x) (connectionVector (cyclicPrev i) x)

private theorem family_axis (c : ℝ) (i j : Fin 3) (x : Space) :
    axisDeriv i ((family c).gauge j) x = c • axisDeriv i (connectionVector j) x := by
  have hd := ((connectionVector_analytic j x).differentiableAt.hasFDerivAt).const_smul c
  change fderiv ℝ (c • connectionVector j) x (axis i) = _
  rw [hd.fderiv]
  rfl

theorem family_magnetic (c : ℝ) (i : Fin 3) (x : Space) :
    spatialMagnetic (family c) i x = c • spatialMagnetic monopole i x +
      (c * (1 - c)) • commutatorPart i x := by
  simp only [spatialMagnetic, spatialCurvature, family_axis]
  simp only [family, monopole, commutatorPart, adjCross_smul_left, adjCross_smul_right,
    mul_smul, smul_sub, sub_smul, one_smul]
  abel

theorem double_cross_axis (x : Space) (i : Fin 3) :
    adjCross (adjCross x (axis (cyclicNext i))) (adjCross x (axis (cyclicPrev i))) =
      x i • x := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicNext, cyclicPrev, adjCross, axis, EuclideanSpace.single] <;> ring

private theorem commutator_radial {R : ℝ} (hR : 0 < R) {n : Space} (hn : ‖n‖ = 1) (i : Fin 3) :
    commutatorPart i (R • n) = (((1 - bpsW R) ^ 2 / R ^ 2) * n i) • n := by
  have hr : ‖R • n‖ = R := by rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hx : R • n ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact hR.ne')
  rw [commutatorPart, connectionVector_radial _ hx, connectionVector_radial _ hx, hr,
    adjCross_smul_left, adjCross_smul_right, double_cross_axis]
  simp only [smul_smul, PiLp.smul_apply, smul_eq_mul]
  congr 1
  field_simp

private theorem family_current (c : ℝ) {R : ℝ} (hR : 0 < R) {n : Space} (hn : ‖n‖ = 1)
    (i : Fin 3) :
    spatialCurrent (family c) i (R • n) = c * spatialCurrent monopole i (R • n) +
      (c * (1 - c) * (1 - bpsW R) ^ 2 * bpsH R / R ^ 2) * n i := by
  rw [spatialCurrent, family_magnetic, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, commutator_radial hR hn i, real_inner_smul_left]
  change c * spatialCurrent monopole i (R • n) + c * (1 - c) *
    (((1 - bpsW R) ^ 2 / R ^ 2 * n i) * ⟪n, higgsVector (R • n)⟫) = _
  rw [higgsVector_ray hn, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

private theorem family_normal (c : ℝ) {R : ℝ} (hR : 0 < R) (n : UnitSphere) :
    (∑ i : Fin 3, (n : Space) i * spatialCurrent (family c) i (R • (n : Space))) =
      c * (∑ i : Fin 3, (n : Space) i * spatialCurrent monopole i (R • (n : Space))) +
        c * (1 - c) * (1 - bpsW R) ^ 2 * bpsH R / R ^ 2 := by
  have hn : ‖(n : Space)‖ = 1 := by simp
  have hs : ∑ i : Fin 3, (n : Space) i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  let K := c * (1 - c) * (1 - bpsW R) ^ 2 * bpsH R / R ^ 2
  calc
    _ = ∑ i : Fin 3, (c * ((n : Space) i * spatialCurrent monopole i (R • (n : Space))) +
        K * (n : Space) i ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [family_current c hR hn]
      unfold K
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one]

/-- Wzór na każdej dodatniej sferze. Część kwadratowa krzywizny odpowiada
za dodatkowy składnik c(1−c). -/
theorem family_flux (c : ℝ) {R : ℝ} (hR : 0 < R) :
    spatialFlux (family c) R = c * spatialFlux monopole R +
      c * (1 - c) * (1 - bpsW R) ^ 2 * bpsH R := by
  let g : UnitSphere → ℝ := fun n =>
    ∑ i : Fin 3, (n : Space) i * spatialCurrent monopole i (R • (n : Space))
  have hc : Continuous g := by
    have hh (i : Fin 3) := (spatialCurrent_contDiff monopole_regular i).continuous
    unfold g
    fun_prop
  have hi : Integrable g solidAngle :=
    integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  simp only [spatialFlux, sphereCurrent, family_normal c hR]
  rw [integral_add (hi.const_mul c) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, sphere_measure]
  field_simp
  ring

end SeedCore.V5.B3Flux

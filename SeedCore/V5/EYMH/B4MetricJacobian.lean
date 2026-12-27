import SeedCore.V5.EYMH.B4MetricTensor

/-!
For a radial change r = R(q) the Jacobian has diagonal entries (1,u,1,1)
where u = R'(q).  A covariant two-form and a contravariant density of weight
one have different transformation laws.  These laws are checked against the
matrix pullback of the metric and its raised density.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric

def factor (u : ℝ) (i : Ix) : ℝ := if i = 1 then u else 1

theorem factor_pos {u : ℝ} (hu : 0 < u) (i : Ix) : 0 < factor u i := by
  unfold factor
  split
  · exact hu
  · exact one_pos

def jac (u : ℝ) : Mat := Matrix.diagonal (factor u)

theorem jac_det (u : ℝ) : (jac u).det = u := by
  rw [jac, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [factor]

def covariant (u : ℝ) (F : Mat) : Mat :=
  Matrix.of fun i j => factor u i * factor u j * F i j

def weighted (u : ℝ) (T : Mat) : Mat :=
  Matrix.of fun i j => u / (factor u i * factor u j) * T i j

theorem covariant_matrix (u : ℝ) (F : Mat) :
    covariant u F = (jac u).transpose * F * jac u := by
  ext i j
  rw [jac, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change factor u i * factor u j * F i j = _
  ring

theorem covariant_skew (u : ℝ) {F : Mat} (h : Skew F) : Skew (covariant u F) := by
  intro i j
  simp only [covariant, Matrix.of_apply]
  rw [h i j, mul_comm (factor u i), mul_neg]

theorem covariant_metric (A B R σ u : ℝ) :
    covariant u (metric A B R σ) = metric A (B * u ^ 2) R σ := by
  rw [covariant_matrix, jac, Matrix.diagonal_transpose, metric, metric,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [factor]
  ring

theorem volume_change {A B R σ u : ℝ} (ha : 0 < A) (hb : 0 < B) (hs : 0 < σ)
    (hu : 0 < u) :
    volume (metric A (B * u ^ 2) R σ) = u * volume (metric A B R σ) := by
  rw [metric_volume ha (mul_pos hb (pow_pos hu 2)) hs, metric_volume ha hb hs,
    Real.sqrt_mul hb.le, Real.sqrt_sq hu.le]
  ring

theorem inverseEntries_change (A B R σ u : ℝ) (i : Ix) :
    inverseEntries A (B * u ^ 2) R σ i = inverseEntries A B R σ i / (factor u i) ^ 2 := by
  fin_cases i
  · simp [inverseEntries, factor]
  · change (B * u ^ 2)⁻¹ = B⁻¹ / u ^ 2
    rw [mul_inv, div_eq_mul_inv]
  · simp [inverseEntries, factor]
  · simp [inverseEntries, factor]

set_option maxHeartbeats 550000 in
/-- Pullback commutes with the metric construction of the excitation, including
the determinant of the Jacobian. -/
theorem density_change {A B R σ u : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 < R)
    (hs : 0 < σ) (hu : 0 < u) (F : Mat) :
    density (metric A (B * u ^ 2) R σ) (covariant u F) =
      weighted u (density (metric A B R σ) F) := by
  ext i j
  have hi := factor_pos hu i
  have hj := factor_pos hu j
  rw [weighted, Matrix.of_apply, density_apply ha (mul_pos hb (pow_pos hu 2)) hr hs,
    density_apply ha hb hr hs, inverseEntries_change, inverseEntries_change,
    Real.sqrt_mul hb.le, Real.sqrt_sq hu.le, covariant, Matrix.of_apply]
  field_simp

end SeedCore.V5.B4Metric

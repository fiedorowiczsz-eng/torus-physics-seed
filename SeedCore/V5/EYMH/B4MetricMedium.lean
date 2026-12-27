import SeedCore.V5.EYMH.B4MetricFrame

/-!
Derivation of the matched electric and magnetic tensors in a flat spherical
comparison frame.  The two principal values are tested on all six independent
entries of the raised density.  Equality with scalar optics is characterized.
-/

set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B4Metric

/-- Principal values in an orthonormal frame. -/
@[ext] structure Medium where
  radial : ℝ
  tangent : ℝ

def Medium.act (n : Medium) (v : Vec) : Vec :=
  ⟨n.radial * v.r, n.tangent * v.th, n.tangent * v.ph⟩

def Medium.invAct (n : Medium) (v : Vec) : Vec :=
  ⟨n.radial⁻¹ * v.r, n.tangent⁻¹ * v.th, n.tangent⁻¹ * v.ph⟩

def scalar (n : ℝ) : Medium := ⟨n, n⟩

/-- Candidate principal values, to be checked against the metric tensor. -/
def optics (A B R q : ℝ) : Medium :=
  ⟨R ^ 2 / (q ^ 2 * Real.sqrt A * Real.sqrt B), Real.sqrt B / Real.sqrt A⟩

theorem optics_pos {A B R q : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hR : 0 < R) (hq : 0 < q) :
    0 < (optics A B R q).radial ∧ 0 < (optics A B R q).tangent := by
  constructor <;> dsimp [optics] <;> positivity

theorem Medium.magnetic_iff {n : Medium} (hr : 0 < n.radial) (ht : 0 < n.tangent)
    (H B : Vec) : H = n.invAct B ↔ B = n.act H := by
  constructor
  · rintro rfl
    ext <;> dsimp [Medium.act, Medium.invAct] <;> field_simp
  · rintro rfl
    ext <;> dsimp [Medium.act, Medium.invAct] <;> field_simp

set_option maxHeartbeats 650000 in
private theorem density_frame_sq {a b R q σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hq : 0 < q) (hσ : 0 < σ) (E M : Vec) :
    density (metric (a ^ 2) (b ^ 2) R σ) (encode q σ E M) =
      encodeDual q σ ((optics (a ^ 2) (b ^ 2) R q).act E)
        ((optics (a ^ 2) (b ^ 2) R q).invAct M) := by
  apply Skew.ext (density_skew _ (faraday_skew _ _)) (excitation_skew _ _)
  all_goals
    rw [density_apply (pow_pos ha 2) (pow_pos hb 2) hR hσ]
    simp [inverseEntries, faraday, excitation, line, flux, optics,
      Medium.act, Medium.invAct, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
    field_simp

/-- Computation of all sixteen components directly from the contraction. -/
theorem density_frame {A B R q σ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hR : 0 < R) (hq : 0 < q) (hσ : 0 < σ) (E M : Vec) :
    density (metric A B R σ) (encode q σ E M) =
      encodeDual q σ ((optics A B R q).act E) ((optics A B R q).invAct M) := by
  simpa only [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le] using
    density_frame_sq (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB) hR hq hσ E M

theorem encodeDual_injective {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) {D H D' H' : Vec}
    (h : encodeDual q σ D H = encodeDual q σ D' H') : D = D' ∧ H = H' := by
  have hc (i j : Ix) := congrArg (fun m : Mat => m i j) h
  have hqσ := (mul_pos hq hσ).ne'
  have hq₂σ := (mul_pos (pow_pos hq 2) hσ).ne'
  exact ⟨Vec.ext (mul_left_cancel₀ hq₂σ (hc 0 1)) (mul_left_cancel₀ hqσ (hc 0 2))
    (mul_left_cancel₀ hq.ne' (hc 0 3)), Vec.ext (hc 2 3) (mul_left_cancel₀ hq.ne' (hc 3 1))
    (mul_left_cancel₀ hqσ (hc 1 2))⟩

/-- The measured constitutive relation forces both D = ε E and B = μ H. -/
theorem constitutive_iff {A B R q σ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hR : 0 < R) (hq : 0 < q) (hσ : 0 < σ) (E M D H : Vec) :
    density (metric A B R σ) (encode q σ E M) = encodeDual q σ D H ↔
      D = (optics A B R q).act E ∧ M = (optics A B R q).act H := by
  obtain ⟨hr, ht⟩ := optics_pos hA hB hR hq
  rw [density_frame hA hB hR hq hσ, ← Medium.magnetic_iff hr ht H M]
  constructor
  · exact fun h => encodeDual_injective hq hσ h.symm
  · rintro ⟨rfl, rfl⟩
    rfl

theorem optics_scalar_iff {A B R q : ℝ} (hA : 0 < A) (hB : 0 < B) (hq : 0 < q) :
    (∃ n, optics A B R q = scalar n) ↔ R ^ 2 = B * q ^ 2 := by
  have ha := Real.sqrt_pos.mpr hA
  have hb := Real.sqrt_pos.mpr hB
  have h : (optics A B R q).radial = (optics A B R q).tangent ↔
      R ^ 2 = B * q ^ 2 := by
    dsimp [optics]
    field_simp
    rw [Real.sq_sqrt hB.le]
  constructor
  · rintro ⟨n, hn⟩
    apply h.mp
    rw [hn]
    rfl
  · exact fun he => ⟨_, Medium.ext (h.mpr he) rfl⟩

theorem areal_scalar_iff {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) :
    (∃ n, optics A B r r = scalar n) ↔ B = 1 := by
  rw [optics_scalar_iff hA hB hr]
  constructor
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 2 hr.ne')
    rw [one_mul, h.symm]
  · rintro rfl
    rw [one_mul]

/-- At Schwarzschild radius coordinate r = 8M/3 one has A = 1/4, B = 4. -/
theorem areal_counterexample {r : ℝ} (hr : 0 < r) :
    optics (1 / 4) 4 r r = ⟨1, 4⟩ ∧ ¬ ∃ n, optics (1 / 4) 4 r r = scalar n := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have he : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, h]
  refine ⟨Medium.ext ?_ ?_, ?_⟩
  · change r ^ 2 / (r ^ 2 * Real.sqrt (1 / 4) * Real.sqrt 4) = 1
    rw [he, h, mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      mul_one, div_self (pow_ne_zero 2 hr.ne')]
  · change Real.sqrt 4 / Real.sqrt (1 / 4) = 4
    rw [he, h]
    norm_num
  · rw [areal_scalar_iff (by norm_num) (by norm_num) hr]
    norm_num

end SeedCore.V5.B4Metric

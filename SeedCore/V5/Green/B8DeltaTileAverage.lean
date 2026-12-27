import SeedCore.V5.Green.B8DeltaTiles

/-!
The sampling map takes actual volume averages on half-open boxes. It is
a contraction for the volume-weighted grid norm. It is well-defined on
equivalence classes, including sources with no continuous representative.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Set InnerProductSpace

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {f : R3 → ℝ}

def tileProbe (L : ℝ) (i : Cube k) := (periodTile L i).indicator (fun _ ↦ (1 : ℝ))

theorem tileProbe_memLp (L : ℝ) (i : Cube k) :
    MemLp (tileProbe L i) 2 (volume.restrict (periodCell L)) :=
  (memLp_period_continuous L (continuous_const (y := (1 : ℝ)))).indicator (measurableSet_periodTile L i).nullMeasurableSet

def tileAverage (L : ℝ) (k : ℕ) : periodL2 L →L[ℝ] (Cube k → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (periodMesh L k ^ 3)⁻¹ • periodPair (tileProbe_memLp L i)

theorem tileAverage_formula (hL : 0 < L)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) (i : Cube k) :
    tileAverage L k (hf.toLp f) i = (∫ x in periodTile L i, f x) / periodMesh L k ^ 3 := by
  change (periodMesh L k ^ 3)⁻¹ * periodPair (tileProbe_memLp L i) (hf.toLp f) = _
  rw [(periodPair_integral (tileProbe_memLp L i) hf).2, inv_mul_eq_div]
  congr 1
  have he (x : R3) : tileProbe L i x * f x = (periodTile L i).indicator f x := by
    by_cases hx : x ∈ periodTile L i <;> simp [tileProbe, hx]
  simp_rw [he]
  rw [setIntegral_indicator (measurableSet_periodTile L i), inter_eq_self_of_subset_right
    (periodTile_subset hL i)]

theorem tileAverage_class (hL : 0 < L) (hf : Continuous f) (i : Cube k) :
    tileAverage L k (periodClass L hf) i = (∫ x in periodTile L i, f x) / periodMesh L k ^ 3 :=
  tileAverage_formula hL (memLp_period_continuous L hf) i

theorem tileAverage_const (hL : 0 < L) (c : ℝ) (i : Cube k) :
    tileAverage L k (periodClass L (continuous_const (y := c))) i = c := by
  have hh := periodMesh_pos hL k
  rw [tileAverage_class hL, setIntegral_const, volumeReal_periodTile hL, smul_eq_mul]
  field_simp

theorem tileAverage_sum (hL : 0 < L) (k : ℕ)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    (∑ i, tileAverage L k (hf.toLp f) i) = (∫ x in periodCell L, f x) / periodMesh L k ^ 3 := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  simp_rw [tileAverage_formula hL hf]
  rw [← Finset.sum_div, ← integral_periodTile_sum hL k (hf.integrable (by norm_num))]

theorem square_mean_le (hL : 0 < L) (i : Cube k)
    (hi : IntegrableOn f (periodTile L i) volume)
    (hj : IntegrableOn (fun x ↦ f x ^ 2) (periodTile L i) volume) :
    periodMesh L k ^ 3 * ((∫ y in periodTile L i, f y) / periodMesh L k ^ 3) ^ 2 ≤
      ∫ y in periodTile L i, f y ^ 2 := by
  let c := (∫ y in periodTile L i, f y) / periodMesh L k ^ 3
  have hh := periodMesh_pos hL k
  have he : periodMesh L k ^ 3 * c = ∫ y in periodTile L i, f y :=
    mul_div_cancel₀ _ (by positivity)
  have hc : IntegrableOn (fun _ : R3 ↦ c ^ 2) (periodTile L i) volume :=
    integrableOn_const (by rw [volume_periodTile]; finiteness)
  have hz : 0 ≤ ∫ y in periodTile L i, (f y - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  simp only [sub_sq, mul_assoc] at hz
  have hu : IntegrableOn (fun y ↦ 2 * (f y * c)) (periodTile L i) volume :=
    (hi.mul_const c).const_mul 2
  have hv : IntegrableOn (fun y ↦ f y ^ 2 - 2 * (f y * c)) (periodTile L i) volume := hj.sub hu
  rw [integral_add hv hc, integral_sub hj hu, integral_const_mul, integral_mul_const,
    setIntegral_const, volumeReal_periodTile hL, smul_eq_mul, ← he] at hz
  change periodMesh L k ^ 3 * c ^ 2 ≤ _
  linarith

theorem tileAverage_bound (hL : 0 < L) (k : ℕ) (u : periodL2 L) :
    meshL2 (periodMesh L k) (tileAverage L k u) ≤ ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hf := Lp.memLp u
  have hi : IntegrableOn (u : R3 → ℝ) (periodCell L) volume := hf.integrable (by norm_num)
  have hj : IntegrableOn (fun x ↦ u x ^ 2) (periodCell L) volume := by
    simp only [sq]
    exact hf.integrable_mul hf
  have he := periodPair_inner hf hf
  rw [Lp.toLp_coeFn, real_inner_self_eq_norm_sq] at he
  simp only [← sq] at he
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [meshL2_sq (periodMesh_pos hL k), he, Finset.mul_sum, integral_periodTile_sum hL k hj]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi' := tileAverage_formula hL hf i
  rw [Lp.toLp_coeFn] at hi'
  rw [hi']
  exact square_mean_le hL i (hi.mono_set (periodTile_subset hL i))
    (hj.mono_set (periodTile_subset hL i))

end SeedCore.V5.B8Delta

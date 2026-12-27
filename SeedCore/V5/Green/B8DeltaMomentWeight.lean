import SeedCore.V5.Green.B8DeltaMomentMass

/-!
The moment data are genuine volume measurements. Their nonnegative
weights have mass h³ and form a partition of unity almost everywhere.
This also gives stability for integrable perturbations of the density.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real InnerProductSpace Set Filter

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {k : ℕ} {f : R3 → ℝ}

def momentWeight (hL : 0 < L) (i : Cube k) : periodL2 L :=
  tensorTent hL (periodMesh L k) ((tileProbe_memLp L i).toLp (tileProbe L i))

theorem momentWeight_nonneg (hL : 0 < L) (i : Cube k) :
    ∀ᵐ x ∂volume.restrict (periodCell L), 0 ≤ momentWeight hL i x := by
  refine tensorTent_nonneg hL _ ?_
  filter_upwards [(tileProbe_memLp L i).coeFn_toLp] with y hy
  rw [hy, tileProbe]
  by_cases he : y ∈ periodTile L i <;> simp [he]

theorem momentWeight_pair (hL : 0 < L) (i : Cube k) (z : periodL2 L) :
    inner ℝ (momentWeight hL i) z = periodMesh L k ^ 3 * momentSource hL k z i := by
  have hh := periodMesh_pos hL k
  rw [momentWeight, ← tensorTent_swap]
  change inner ℝ _ _ = periodMesh L k ^ 3 * ((periodMesh L k ^ 3)⁻¹ *
    inner ℝ ((tileProbe_memLp L i).toLp _) (tensorTent hL (periodMesh L k) z))
  rw [mul_inv_cancel_left₀ (by positivity)]

theorem momentWeight_mass (hL : 0 < L) (i : Cube k) :
    (∫ y in periodCell L, momentWeight hL i y) = periodMesh L k ^ 3 := by
  rw [← periodPair_one, real_inner_comm, momentWeight_pair, momentSource_constant, mul_one]

theorem momentWeight_sum (hL : 0 < L) (k : ℕ) :
    (∑ i : Cube k, momentWeight hL i) = periodClass L (continuous_const (y := 1)) := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have hh := periodMesh_pos hL k
  rw [sum_inner, periodPair_one]
  simp_rw [momentWeight_pair]
  rw [← Finset.mul_sum, momentSource_sum, mul_div_cancel₀ _ (by positivity)]

theorem momentWeight_partition (hL : 0 < L) (k : ℕ) :
    ∀ᵐ y ∂volume.restrict (periodCell L),
      (∑ i : Cube k, momentWeight hL i y) = 1 ∧
        ∀ i : Cube k, 0 ≤ momentWeight hL i y ∧ momentWeight hL i y ≤ 1 := by
  have he := Lp.coeFn_fun_finsetSum Finset.univ (fun i : Cube k ↦ momentWeight hL i)
  rw [momentWeight_sum] at he
  have hs := he.symm.trans (periodClass_ae L (continuous_const (y := 1)))
  filter_upwards [hs, ae_all_iff.mpr (fun i : Cube k ↦ momentWeight_nonneg hL i)] with y hy hn
  refine ⟨hy, fun i ↦ ⟨hn i, ?_⟩⟩
  exact (Finset.single_le_sum (f := fun j : Cube k ↦ momentWeight hL j y)
    (fun j _ ↦ hn j) (Finset.mem_univ i)).trans_eq hy

theorem momentSource_integral (hL : 0 < L) (i : Cube k)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    IntegrableOn (fun y ↦ momentWeight hL i y * f y) (periodCell L) volume ∧
      momentSource hL k (hf.toLp f) i =
        (∫ y in periodCell L, momentWeight hL i y * f y) / periodMesh L k ^ 3 := by
  have hh := periodMesh_pos hL k
  refine ⟨(Lp.memLp (momentWeight hL i)).integrable_mul hf, ?_⟩
  have he := periodPair_inner (Lp.memLp (momentWeight hL i)) hf
  rw [Lp.toLp_coeFn, momentWeight_pair] at he
  rw [← he, mul_div_cancel_left₀ _ (by positivity)]

theorem momentSource_L1_bound (hL : 0 < L) (k : ℕ)
    (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    periodMesh L k ^ 3 * (∑ i, |momentSource hL k (hf.toLp f) i|) ≤
      ∫ y in periodCell L, |f y| := by
  have hh := periodMesh_pos hL k
  have ha := hf.norm
  simp_rw [← Real.norm_eq_abs (f _)]
  rw [← momentSource_mass hL k ha]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [(momentSource_integral hL i hf).2, (momentSource_integral hL i ha).2, abs_div,
    abs_of_pos (by positivity : 0 < periodMesh L k ^ 3)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [momentWeight_nonneg hL i] with y hy
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hy]

end SeedCore.V5.B8Delta

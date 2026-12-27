import SeedCore.V5.Green.B8DeltaPeriodicInverse

/-!
Comparison of inverses on two different finite grids. Their translation
averages commute. Consistency on the Laplacian and the uniform mass bound
then give a Cauchy estimate for every classical periodic density, without
having to start with a potential for the density.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Laplacian
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L B C : ℝ} {f g : R3 → ℝ}

/-- The SEED inverse at a continuously varying origin of the sampling grid. -/
def torusSample (L : ℝ) (k : ℕ) (f : R3 → ℝ) (x : R3) :=
  sampledPotential k (periodMesh L k) (fun y ↦ f (y + x))

theorem torusSample_zero (L : ℝ) (k : ℕ) (f : R3 → ℝ) :
    torusSample L k f 0 = sampledPotential k (periodMesh L k) f := by
  simp only [torusSample, add_zero]

theorem torusSample_const (hL : 0 < L) (k : ℕ) (c : ℝ) (x : R3) :
    torusSample L k (fun _ ↦ c) x = 0 := by
  rw [torusSample, sampledPotential_eq k (periodMesh_pos hL k), ← Finset.sum_mul]
  have hz : (∑ i, pointGreen k i) = 0 := chargeGreen_zero_mean (m := k) (center k)
  rw [hz, zero_mul, zero_mul]

theorem torusSample_sub (L : ℝ) (k : ℕ) (f g : R3 → ℝ) (x : R3) :
    torusSample L k (f - g) x = torusSample L k f x - torusSample L k g x :=
  sampledPotential_sub k _ (fun y ↦ f (y + x)) (fun y ↦ g (y + x))

theorem torusSample_comm (L : ℝ) (m n : ℕ) (f : R3 → ℝ) (x : R3) :
    torusSample L m (torusSample L n f) x = torusSample L n (torusSample L m f) x := by
  simp only [torusSample, sampledPotential, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_left_comm, mul_left_comm]

theorem torusSample_bound (hL : 0 < L) (k : ℕ) (hb : ∀ x, |f x| ≤ B) (x : R3) :
    |torusSample L k f x| ≤ 3 * L ^ 2 * B := by
  have hn := (abs_nonneg _).trans (hb 0)
  have hh := periodMesh_pos hL k
  rw [torusSample, sampledPotential_eq k hh, abs_mul, abs_of_nonneg (sq_nonneg (periodMesh L k))]
  have hm : (∑ i, |pointGreen k i|) ≤ 3 * ((k : ℝ) + 1) ^ 2 :=
    chargeGreen_abs_sum (m := k) (center k)
  calc
    _ ≤ (∑ i, |pointGreen k i| * B) * periodMesh L k ^ 2 := by
      refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (sq_nonneg _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    _ ≤ 3 * ((k : ℝ) + 1) ^ 2 * B * periodMesh L k ^ 2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hn) (sq_nonneg _)
    _ = _ := by
      rw [mul_right_comm _ B, mul_assoc (3 : ℝ), ← mul_pow, periodMesh_width]

theorem torusSample_consistency (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 4 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x,
      |torusSample L k (-(Δ f)) x - periodNormalized L f x| ≤ C * periodMesh L k ^ 2 := by
  obtain ⟨M₂, h₂₀, h₂⟩ := hp.derivative_bound hL hf (n := 2) (by decide)
  obtain ⟨M₄, h₄₀, h₄⟩ := hp.derivative_bound hL hf (n := 4) le_rfl
  refine ⟨3 * L ^ 2 * M₄ / 4 + 8 * M₂, by positivity, ?_⟩
  intro k x
  have he := meshNewton_periodic_shift_bound hp (periodMesh_width L k) (periodMesh_pos hL k)
    hf h₂ h₄ x (center k)
  rw [grid_center, zero_add, meshNewton_center k (periodMesh_pos hL k)] at he
  exact he

theorem torusSample_compare (hL : 0 < L)
    (hc : ∀ k x, |torusSample L k g x - periodNormalized L f x| ≤ C * periodMesh L k ^ 2)
    (m n : ℕ) (x : R3) :
    |torusSample L m (torusSample L n g) x - torusSample L m f x| ≤
      3 * L ^ 2 * C * periodMesh L n ^ 2 := by
  have hb : ∀ y, |(torusSample L n g - periodNormalized L f) y| ≤ C * periodMesh L n ^ 2 := hc n
  have he := torusSample_bound hL m hb x
  rw [torusSample_sub, periodNormalized, torusSample_sub, torusSample_const hL, sub_zero,
    ← mul_assoc] at he
  exact he

/-- No divisibility or relation between the two lattice periods is needed. -/
theorem torusSample_cauchy_bound (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 4 f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m n x,
      |torusSample L m f x - torusSample L n f x| ≤
        D * periodMesh L m ^ 2 + D * periodMesh L n ^ 2 := by
  obtain ⟨C, hC, hc⟩ := torusSample_consistency hL hp hf
  refine ⟨3 * L ^ 2 * C, by positivity, ?_⟩
  intro m n x
  have he := torusSample_compare hL hc m n x
  have he' := torusSample_compare hL hc n m x
  rw [torusSample_comm, abs_sub_comm] at he
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add he he')

theorem torusSample_cauchy (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 4 f) (x : R3) :
    CauchySeq (fun k ↦ torusSample L k f x) := by
  obtain ⟨D, _, hd⟩ := torusSample_cauchy_bound hL hp hf
  have ht := ((periodMesh_tendsto L).pow 2).const_mul D
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, ?_⟩
  intro m hm n hn'
  rw [Real.dist_eq]
  exact (hd m n x).trans_lt ((add_lt_add (hn m hm) (hn n hn')).trans_eq (add_halves ε))

/-- The inverse constructed by a convergent sequence of actual inverses. -/
def torusPotential (L : ℝ) (f : R3 → ℝ) (x : R3) :=
  limUnder atTop (fun k ↦ torusSample L k f x)

theorem torusSample_tendsto (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 4 f) (x : R3) :
    Tendsto (fun k ↦ torusSample L k f x) atTop (𝓝 (torusPotential L f x)) :=
  (torusSample_cauchy hL hp hf x).tendsto_limUnder

theorem torusSample_rate (hL : 0 < L) (hp : cubePeriodic L f) (hf : ContDiff ℝ 4 f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k x,
      |torusSample L k f x - torusPotential L f x| ≤ D * periodMesh L k ^ 2 := by
  obtain ⟨D, hD, hd⟩ := torusSample_cauchy_bound hL hp hf
  refine ⟨D, hD, ?_⟩
  intro k x
  have ht := (((periodMesh_tendsto L).pow 2).const_mul D).const_add (D * periodMesh L k ^ 2)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at ht
  exact le_of_tendsto_of_tendsto'
    ((tendsto_const_nhds.sub (torusSample_tendsto hL hp hf x)).abs) ht
    (fun n ↦ hd k n x)

end SeedCore.V5.B8Delta

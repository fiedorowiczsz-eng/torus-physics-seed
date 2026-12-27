import SeedCore.V5.Optics.B5ShapiroFrequency

/-!
Jawne warunki wystarczające na rozdzielczość dla przedziału
częstości. D oznacza górne ograniczenie modułu dt. B ogranicza
iloczyn długości odcinka i modułu fizycznej częstości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology

variable {N : ℕ} {B D M H dt Ω τ : ℝ}

/-- Tylko parametry siatki, bez danych rozwiązania. -/
structure Mesh (B D M : ℝ) (N : ℕ) : Prop where
  positive : 0 < N
  spatial : B < N
  temporal : D * B < N
  transfer : 4 * M * B ^ 2 ≤ N

theorem mesh_eventually (B D M : ℝ) : ∀ᶠ N in atTop, Mesh B D M N := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hn.eventually (eventually_gt_atTop B),
    hn.eventually (eventually_gt_atTop (D * B)),
    hn.eventually (eventually_ge_atTop (4 * M * B ^ 2))] with n h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

theorem physical_scale (hN : 0 < N) (hp : |H * Ω| ≤ B) :
    (N : ℝ) * |H / N * Ω| ≤ B := by
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos (by positivity : 0 < (N : ℝ)),
    mul_div_cancel₀ _ (by positivity)]
  exact hp

theorem Mesh.resolved (hm : Mesh B D M N) (hM : 0 ≤ M) (hd : dt ≠ 0)
    (ht : |dt| ≤ D) (hn : τ ≠ 0) (hp : (N : ℝ) * |τ| ≤ B) :
    let w := calibrated dt τ
    w ≠ 0 ∧ |w| ≤ 1 ∧ |dt * w / 2| < 1 ∧
      (N : ℝ) * |w| ≤ B ∧ 4 * (N : ℝ) * (M * w ^ 2) ≤ 1 := by
  let w := calibrated dt τ
  have hN : 0 < (N : ℝ) := by exact_mod_cast hm.positive
  have hx : |τ| < 1 := lt_of_mul_lt_mul_left
    (by simpa using hp.trans_lt hm.spatial : (N : ℝ) * |τ| < N * (1 : ℝ)) hN.le
  have hD := (abs_nonneg dt).trans ht
  have hu : |dt * τ| < 1 := by
    apply lt_of_mul_lt_mul_left _ hN.le
    rw [abs_mul, mul_left_comm, mul_one]
    exact (mul_le_mul ht hp (by positivity) hD).trans_lt hm.temporal
  obtain ⟨_, hs, _, _, _⟩ := resolved_frequency hd hn hx hu
  have hz : w ≠ 0 := by
    intro he
    change sin (angle 1 w / 2) ≠ 0 at hs
    simp [he, angle] at hs
  have hh : |w| ≤ |τ| := calibrated_bound hd _
  have hb : (N : ℝ) * |w| ≤ B := (mul_le_mul_of_nonneg_left hh hN.le).trans hp
  refine ⟨hz, hh.trans hx.le, ?_, hb, ?_⟩
  · rw [abs_mul] at hu
    change |dt * w / 2| < 1
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left hh (abs_nonneg dt)]
  · have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2)
      (show 0 ≤ 4 * M by positivity)
    rw [mul_pow, sq_abs] at hh'
    apply le_of_mul_le_mul_left _ hN
    change (N : ℝ) * (4 * N * (M * w ^ 2)) ≤ (N : ℝ) * 1
    linarith [hm.transfer]

private theorem cosine_error (x : ℝ) : |cos x - 1| ≤ x ^ 2 / 2 := by
  have hh := cos_two_mul_eq_one_sub (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one x))]
  nlinarith [sq_le_sq.mpr (show |sin (x / 2)| ≤ |x / 2| from abs_sin_le_abs)]

theorem Mesh.cosine (hm : Mesh B D M N) (ht : |dt| ≤ D) (hp : (N : ℝ) * |τ| ≤ B) :
    |cos (dt * τ / 2) - 1| ≤ ((D * B) ^ 2 / 8) / (N : ℝ) ^ 2 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast hm.positive
  have hh := mul_le_mul ht hp (by positivity) ((abs_nonneg dt).trans ht)
  have he := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow, mul_pow, sq_abs, sq_abs] at he
  refine (cosine_error _).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

end SeedCore.V5.B5Shapiro

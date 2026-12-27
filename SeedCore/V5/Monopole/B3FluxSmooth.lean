import SeedCore.V5.Monopole.B3FluxBase

/-!
# Gładka normalizacja i obcięcia jednowymiarowe

Do obliczeń z twierdzeniem Gaussa potrzebne są prądy gładkie również w rdzeniu.
Mnożnik zależy od kwadratu normy, a na zewnątrz przywraca dokładnie kierunek.
Obcięcie na skali δ ma amplitudę malejącą do zera i ograniczenie pochodnej
niezależne od δ.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Przejście od zbieżności przestrzennej do jednolitych stwierdzeń na sferach. -/
theorem eventually_on_spheres {P : Space → Prop} (h : ∀ᶠ x in cocompact Space, P x) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Space, ‖x‖ = R → P x := by
  rwa [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h

theorem Vacuum.on_spheres {p : SpatialFields} (h : Vacuum p) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Space, ‖x‖ = R → 1 / 2 < ‖p.higgs x‖ ∧ ‖p.higgs x‖ < 2 := by
  apply eventually_on_spheres
  exact h.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

namespace Smooth

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

theorem bump_one {t : ℝ} (h : |t| ≤ 1) : bump t = 1 :=
  bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bump] using h)

theorem bump_zero {t : ℝ} (h : 2 ≤ |t|) : bump t = 0 :=
  bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using h)

/-- Dla s ≥ 1/4 jest to odwrotność pierwiastka z s, na całej prostej funkcja gładka. -/
def scale (s : ℝ) : ℝ := (√(√(s ^ 2 + bump (8 * s))))⁻¹

theorem scale_contDiff : ContDiff ℝ 2 scale := by
  have hp (s : ℝ) : 0 < s ^ 2 + bump (8 * s) := by
    by_cases h : s = 0
    · simpa [h] using (show 0 < bump 0 by rw [bump_one (by norm_num)]; norm_num)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) bump.nonneg
  have hd : ContDiff ℝ 2 (fun s : ℝ => s ^ 2 + bump (8 * s)) :=
    (contDiff_id.pow 2).add (bump.contDiff.comp (contDiff_const.mul contDiff_id))
  exact ((hd.sqrt (fun s => (hp s).ne')).sqrt
    (fun s => (sqrt_pos_of_pos (hp s)).ne')).inv
      (fun s => (sqrt_pos_of_pos (sqrt_pos_of_pos (hp s))).ne')

theorem scale_sq {t : ℝ} (h : 1 / 2 ≤ t) : scale (t ^ 2) = t⁻¹ := by
  have h₀ : 0 ≤ t := by linarith
  have h₁ : 2 ≤ |8 * t ^ 2| := by rw [abs_of_nonneg (by positivity)]; nlinarith
  rw [scale, bump_zero h₁, add_zero, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq h₀]

/-- Obcięcie liniowe w pobliżu zera. -/
def clip (t : ℝ) : ℝ := t * bump t

theorem clip_contDiff : ContDiff ℝ 1 clip := contDiff_id.mul bump.contDiff

theorem clip_small {t : ℝ} (h : |t| ≤ 1) : clip t = t := by rw [clip, bump_one h, mul_one]

theorem clip_bound (t : ℝ) : |clip t| ≤ 2 := by
  rcases le_total 2 |t| with h | h
  · rw [clip, bump_zero h, mul_zero, abs_zero]
    norm_num
  · rw [clip, abs_mul, abs_of_nonneg (bump.nonneg' t)]
    exact (mul_le_of_le_one_right (abs_nonneg _) bump.le_one).trans h

theorem clip_deriv_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |deriv clip t| ≤ K := by
  have hc : HasCompactSupport clip := bump.hasCompactSupport.mul_left (f := id)
  obtain ⟨K, hK⟩ := hc.deriv.exists_bound_of_continuous
    (clip_contDiff.continuous_deriv le_rfl)
  simp only [Real.norm_eq_abs] at hK
  exact ⟨K, (abs_nonneg _).trans (hK 0), hK⟩

/-- Poprawka od pola do kierunku, obcięta na skali δ. -/
def cut (δ s : ℝ) : ℝ := δ * clip ((1 - scale s) / δ)

theorem cut_contDiff (δ : ℝ) : ContDiff ℝ 1 (cut δ) :=
  contDiff_const.mul (clip_contDiff.comp
    ((contDiff_const.sub (scale_contDiff.of_le (by norm_num))).div_const δ))

theorem cut_bound {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : |cut δ s| ≤ 2 * δ := by
  rw [cut, abs_mul, abs_of_pos hδ, mul_comm]
  exact mul_le_mul_of_nonneg_right (clip_bound _) hδ.le

theorem cut_small {δ s : ℝ} (hδ : 0 < δ) (h : |1 - scale s| ≤ δ) :
    cut δ s = 1 - scale s := by
  have ht : |(1 - scale s) / δ| ≤ 1 := by
    rw [abs_div, abs_of_pos hδ, div_le_one hδ]
    exact h
  rw [cut, clip_small ht, mul_div_cancel₀ _ hδ.ne']

theorem cut_deriv {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    deriv (cut δ) s = deriv clip ((1 - scale s) / δ) * (-deriv scale s) := by
  have hd := (((scale_contDiff.differentiable (by norm_num)) s).hasDerivAt.const_sub
    (1 : ℝ)).div_const δ
  have ht := ((clip_contDiff.differentiable one_ne_zero _).hasDerivAt.comp s hd).const_mul δ
  refine ht.deriv.trans ?_
  field_simp [hδ.ne']

theorem scale_bounds :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Icc (0 : ℝ) 4, |scale s| ≤ L ∧ |deriv scale s| ≤ L := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    scale_contDiff.continuous.continuousOn
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (scale_contDiff.continuous_deriv (by norm_num)).continuousOn
  simp only [Real.norm_eq_abs] at hK hL
  exact ⟨max K L, le_trans ((abs_nonneg _).trans (hK 0 (by simp))) (le_max_left _ _),
    fun s hs => ⟨(hK s hs).trans (le_max_left _ _), (hL s hs).trans (le_max_right _ _)⟩⟩

theorem cut_bounds :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ s ∈ Set.Icc (0 : ℝ) 4,
      |cut δ s| ≤ L ∧ |deriv (cut δ) s| ≤ L := by
  obtain ⟨K, hK, hK'⟩ := clip_deriv_bound
  obtain ⟨L, hL, hL'⟩ := scale_bounds
  refine ⟨max 2 (K * L), by positivity, fun δ hδ hu s hs => ⟨?_, ?_⟩⟩
  · exact (cut_bound hδ s).trans (le_trans (by linarith : 2 * δ ≤ 2) (le_max_left _ _))
  · rw [cut_deriv hδ, abs_mul, abs_neg]
    exact (mul_le_mul (hK' _) (hL' s hs).2 (abs_nonneg _) hK).trans (le_max_right _ _)

end Smooth

/-- Na wszystkich dostatecznie dużych sferach obcięcie jest dokładnie różnicą
mnożników pola i kierunku. -/
theorem Vacuum.cut_eq {p : SpatialFields} (h : Vacuum p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Space, ‖x‖ = R →
      Smooth.cut δ (‖p.higgs x‖ ^ 2) = 1 - Smooth.scale (‖p.higgs x‖ ^ 2) := by
  have hs := (Smooth.scale_contDiff.continuous.tendsto (1 ^ 2)).comp (h.pow 2)
  rw [Smooth.scale_sq (by norm_num), inv_one] at hs
  apply eventually_on_spheres
  filter_upwards [Metric.tendsto_nhds.mp hs δ hδ] with x hx
  apply Smooth.cut_small hδ
  rw [dist_comm, Real.dist_eq] at hx
  exact hx.le

end SeedCore.V5.B3Flux

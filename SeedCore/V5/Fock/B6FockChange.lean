import SeedCore.V5.Fock.B6FockCone
import SeedCore.V5.Fock.B6FockSurface
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# B6.3. Od stożka do standardowej miary na S³

Najpierw liczymy objętość stożka nad zbiorem borelowskim. Rachunek
w ℝ≥0∞ nie wymaga założenia skończoności całki jakobianu. Wynik daje
identyfikację miar, kryterium całkowalności oraz wzór na całki Bochnera.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Fock

open Set Metric WithLp MeasureTheory Filter
open scoped ENNReal Pointwise

def band (t : Set P) : Set W := toLp 2 '' (Ioo (0 : ℝ) 1 ×ˢ t)

theorem toLp_embedding : MeasurableEmbedding (@toLp 2 (ℝ × P)) :=
  (MeasurableEquiv.toLp 2 (ℝ × P)).measurableEmbedding

theorem band_measurable {t : Set P} (ht : MeasurableSet t) : MeasurableSet (band t) :=
  toLp_embedding.measurableSet_image' (measurableSet_Ioo.prod ht)

theorem band_pos {t : Set P} {x : W} (hx : x ∈ band t) : 0 < x.fst := by
  rcases hx with ⟨y, hy, rfl⟩
  exact hy.1.1

theorem radial_factor :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 3)) = (4 : ℝ≥0∞)⁻¹ := by
  have h := Measure.volumeIoiPow_apply_Iio 3 ⟨1, mem_Ioi.mpr one_pos⟩
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ => ENNReal.ofReal (r ^ 3)),
    image_subtype_val_Ioi_Iio] at h
  norm_num [ENNReal.ofReal_div_of_pos, one_div, ENNReal.ofReal_inv_of_pos] at h
  exact h

variable {a : ℝ} (ha : 0 < a)
include ha

theorem sector_chart (s : Set S) :
    sector (s \ {pole}) = frame '' (cone a '' band (chart ha ⁻¹' s)) := by
  ext v
  constructor
  · rintro ⟨r, hr, _, ⟨x, ⟨hx, hne⟩, rfl⟩, rfl⟩
    have hx' := chart_back ha (u := x) hne
    refine ⟨_, ⟨_, ⟨(r, back a x), ⟨hr, ?_⟩, rfl⟩, rfl⟩, ?_⟩
    · change chart ha (back a x) ∈ s
      rwa [hx']
    · rw [cone, LinearIsometryEquiv.apply_symm_apply]
      change r • (chart ha (back a x)).val = _
      rw [hx']
  · rintro ⟨_, ⟨_, ⟨⟨r,p⟩, ⟨hr,hp⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨r, hr, _, ⟨chart ha p, ⟨hp, chart_ne_pole ha p⟩, rfl⟩, ?_⟩
    exact (frame.apply_symm_apply _).symm

theorem cone_volume {t : Set P} (ht : MeasurableSet t) :
    4 * volume (cone a '' band t) = ∫⁻ p in t, ENNReal.ofReal (J a p) := by
  have hb := band_measurable ht
  have hd : ∀ x ∈ band t, HasFDerivWithinAt (cone a) (fderiv ℝ (cone a) x) (band t) x :=
    fun x _ => (differentiable_cone ha x).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn (cone a) (band t) :=
    (cone_injOn ha).mono (fun _ hx => band_pos hx)
  have he : volume (cone a '' band t) =
      ∫⁻ x in band t, ENNReal.ofReal (x.fst ^ 3) * ENNReal.ofReal (J a x.snd) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hb hd hi]
    apply setLIntegral_congr_fun hb
    intro x hx
    dsimp only
    rw [cone_jacobian ha x (band_pos hx), ENNReal.ofReal_mul (pow_nonneg (band_pos hx).le 3)]
  rw [he, band,
    ← (WithLp.volume_preserving_toLp ℝ P).setLIntegral_comp_emb toLp_embedding,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 3)) := by fun_prop
  have hn : Measurable (fun p : P => ENNReal.ofReal (J a p)) :=
    (continuous_J ha).measurable.ennreal_ofReal
  change 4 * (∫⁻ x : ℝ × P, ENNReal.ofReal (x.1 ^ 3) * ENNReal.ofReal (J a x.2)
      ∂(volume.restrict (Ioo 0 1)).prod (volume.restrict t)) = _
  rw [lintegral_prod_mul hm.aemeasurable hn.aemeasurable, radial_factor, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Postać dla zbiorów, z ewentualnym biegunem po lewej stronie. -/
theorem area_chart {s : Set S} (hs : MeasurableSet s) :
    surface s = ∫⁻ p in chart ha ⁻¹' s, ENNReal.ofReal (J a p) := by
  rw [← measure_sdiff_null (s := s) (surface_singleton pole),
    surface_apply (hs.diff (measurableSet_singleton pole)), sector_chart ha,
    volume_orthogonal_image, cone_volume ha ((chart_embedding ha).measurable hs)]

/-- Miara jest wyprowadzona z objętości euklidesowej w ℝ⁴. -/
theorem chart_preserving :
    MeasurePreserving (chart ha) (volume.withDensity (fun p => ENNReal.ofReal (J a p))) surface := by
  have hm := (chart_embedding ha).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), area_chart ha hs]

theorem ae_chart (pred : S → Prop) :
    (∀ᵐ u ∂surface, pred u) ↔ (∀ᵐ p ∂volume, pred (chart ha p)) := by
  rw [← (chart_preserving ha).map_eq, (chart_embedding ha).ae_map_iff,
    ae_withDensity_iff (continuous_J ha).measurable.ennreal_ofReal]
  exact ⟨fun h => h.mono (fun p hp => hp (ENNReal.ofReal_pos.mpr (J_pos ha p)).ne'),
    fun h => h.mono (fun _ hp _ => hp)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrable_chart_iff (f : S → E) :
    Integrable f surface ↔ Integrable (fun p => J a p • f (chart ha p)) volume := by
  rw [← (chart_preserving ha).integrable_comp_emb (chart_embedding ha),
    integrable_withDensity_iff_integrable_smul' (continuous_J ha).measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (J_pos ha _).le]

theorem integral_chart (f : S → E) :
    (∫ u, f u ∂surface) = ∫ p, J a p • f (chart ha p) := by
  rw [← (chart_preserving ha).integral_comp (chart_embedding ha),
    integral_withDensity_eq_integral_toReal_smul (continuous_J ha).measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (J_pos ha _).le]

end SeedCore.V5.B6Fock

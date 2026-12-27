import SeedCore.V5.Monopole.B3FluxSmooth
import SeedCore.V5.Monopole.B3FluxWeights
import SeedCore.V5.Monopole.B3FluxCurrent

/-!
# Granica strumienia po normalizacji Higgsa

Nie wolno mnożyć małego błędu normalizacji przez pole sfery i zakładać,
że wynik maleje. Dla dowolnego δ gładko obcięty błąd daje na dostatecznie
dalekich sferach dokładną różnicę prądów. Na każdej ustalonej sferze jego
strumień jest mały dla małego δ. Pomiędzy tymi sferami zmianę strumienia
kontroluje ogon energii, z jednym ograniczeniem niezależnym od δ.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Wygładzenie kierunku w pobliżu zer. Na obszarze ‖Φ‖ ≥ 1/2 jest to Φ / ‖Φ‖. -/
def normalized (p : SpatialFields) : SpatialFields := weighted p Smooth.scale

variable {p : SpatialFields}

theorem normalized_regular (hp : RegularFields p) : RegularFields (normalized p) :=
  weighted_regular hp (Smooth.scale_contDiff.of_le (by norm_num))

theorem normalized_higgs {x : Space} (hx : 1 / 2 ≤ ‖p.higgs x‖) :
    (normalized p).higgs x = unitHiggs p x := by
  simp only [normalized, weighted, unitHiggs, Smooth.scale_sq hx]

theorem normalized_unit {x : Space} (hx : 1 / 2 ≤ ‖p.higgs x‖) :
    ‖(normalized p).higgs x‖ = 1 := by
  have hn : 0 < ‖p.higgs x‖ := by linarith
  rw [normalized_higgs hx, unitHiggs, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hn, inv_mul_cancel₀ hn.ne']

private def cutField (p : SpatialFields) (δ : ℝ) : SpatialFields := weighted p (Smooth.cut δ)

private theorem cut_regular (hp : RegularFields p) (δ : ℝ) : RegularFields (cutField p δ) :=
  weighted_regular hp (Smooth.cut_contDiff δ)

private theorem cut_matches (hv : Vacuum p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop,
      sphereCurrent (spatialCurrent p - spatialCurrent (normalized p)) R =
        sphereCurrent (spatialCurrent (cutField p δ)) R := by
  filter_upwards [hv.cut_eq hδ, eventually_ge_atTop (0 : ℝ)] with R hR hr
  apply sphereCurrent_congr hr
  intro i x hx
  simp only [Pi.sub_apply, normalized, cutField, weighted_current, hR x hx, sub_mul, one_mul]

private theorem cut_small_fixed (hp : RegularFields p) {r : ℝ} (hr : 0 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ |sphereCurrent (spatialCurrent (cutField p δ)) r| < ε := by
  let f : Space → ℝ := fun x => ∑ i : Fin 3, |spatialCurrent p i x|
  have hf : Continuous f := continuous_finsetSum _
    (fun i _ => (spatialCurrent_contDiff hp i).continuous.abs)
  have hc : Continuous (fun t : ℝ => 3 * (2 * t * sphericalLayer f r)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => 3 * (2 * t * sphericalLayer f r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hpδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have huδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ, hu, hsmall⟩ :=
    (hpδ.and (huδ.and (ht.eventually (gt_mem_nhds hε)))).exists
  refine ⟨δ, hδ, le_of_lt hu, ?_⟩
  have hb (i : Fin 3) (x : Space) (_hx : ‖x‖ = r) :
      |spatialCurrent (cutField p δ) i x| ≤ 2 * δ * f x := by
    rw [cutField, weighted_current, abs_mul]
    exact mul_le_mul (Smooth.cut_bound hδ _) (Finset.single_le_sum
      (f := fun j => |spatialCurrent p j x|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
        (abs_nonneg _) (by positivity)
  have he := sphereCurrent_le_layer
    (J := spatialCurrent (cutField p δ)) (f := fun x => 2 * δ * f x)
    (fun i => (spatialCurrent_contDiff (cut_regular hp δ) i).continuous)
    (continuous_const.mul hf) hr hb
  rw [layer_const_mul] at he
  exact he.trans_lt hsmall

private theorem cut_envelope (hp : RegularFields p) (hi : Integrable (spatialMass p)) :
    ∃ E : Space → ℝ, Integrable E ∧ (∀ x, 0 ≤ E x) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x : Space, ‖p.higgs x‖ ≤ 2 →
        |cartesianDiv (spatialCurrent (cutField p δ)) x| ≤ E x := by
  obtain ⟨L, hL, hb⟩ := Smooth.cut_bounds
  refine ⟨fun x => (9 * L * (4 * π)) * spatialMass p x, hi.const_mul _, ?_, ?_⟩
  · intro x
    exact mul_nonneg (by positivity) (spatialMass_nonnegative _ _)
  · intro δ hδ hu x hx
    apply weighted_div_bound hp (Smooth.cut_contDiff δ) hx hL
    exact hb δ hδ hu _ ⟨sq_nonneg _, by nlinarith [norm_nonneg (p.higgs x)]⟩

/-- Błąd normalizacji ma strumień zbieżny do zera, bez zadanego tempa
przechodzenia modułu Higgsa do jedności. -/
theorem normalization_error_tendsto (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) :
    Tendsto (sphereCurrent (spatialCurrent p - spatialCurrent (normalized p))) atTop (𝓝 0) := by
  obtain ⟨E, hE, hpos, hb⟩ := cut_envelope hp hi
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hv.on_spheres
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, htail⟩ := ((eventually_ge_atTop (max 0 r₀)).and
    (tail_small hE (half_pos hε))).exists
  obtain ⟨hr, hfar⟩ := max_le_iff.mp hr
  obtain ⟨δ, hδ, hu, hsmall⟩ := cut_small_fixed hp hr (half_pos hε)
  filter_upwards [cut_matches hv hδ, eventually_ge_atTop r] with R hR hle
  have hd := sphereCurrent_change (spatialCurrent_contDiff (cut_regular hp δ)) hE hpos hr hle
    (fun x hx => hb δ hδ hu x (hr₀ _ (hfar.trans hx) x rfl).2.le)
  rw [hR, Real.dist_eq, sub_zero]
  have ht := abs_sub_le (sphereCurrent (spatialCurrent (cutField p δ)) R)
    (sphereCurrent (spatialCurrent (cutField p δ)) r) 0
  rw [sub_zero, sub_zero] at ht
  linarith

/-- Wartość graniczna wyznaczona przez całki objętościowe SEED. -/
def fluxValue (p : SpatialFields) : ℝ :=
  spatialEnergy p - ∫ x : Space, spatialDefect p x

theorem normalized_flux_tendsto (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) :
    Tendsto (spatialFlux (normalized p)) atTop (𝓝 (fluxValue p)) := by
  have ht := (spatialFlux_tendsto hp hi).sub ((normalization_error_tendsto hp hi hv).div_const
    (4 * π))
  rw [zero_div, sub_zero] at ht
  refine ht.congr (fun R => ?_)
  rw [sphereCurrent_sub (fun i => (spatialCurrent_contDiff hp i).continuous)
    (fun i => (spatialCurrent_contDiff (normalized_regular hp) i).continuous),
    spatialFlux, spatialFlux, sub_div, sub_sub_cancel]

end SeedCore.V5.B3Flux

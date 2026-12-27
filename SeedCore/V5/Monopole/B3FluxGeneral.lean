import SeedCore.V5.Monopole.B3FluxIdentity
import SeedCore.V5.Monopole.B3FluxNormalize
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Strumień a stopień dla ogólnych pól o skończonej energii

Wystarczy regularność SEED i zbieżność modułu do jedności w nieskończoności.
Zanik gradientu w sensie punktowym nie jest potrzebny. Twierdzenia o całkowitości
i stałości stopnia można przyłączyć niezależnie.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

variable {p : SpatialFields} {q : ℝ}

/-- Dokładny wzór na dostatecznie zewnętrznej sferze. Wystarcza jawna
dolna granica amplitudy na tej sferze. -/
theorem normalized_identity (hp : RegularFields p) {R : ℝ} (hR : 0 < R)
    (hu : ∀ x : Space, ‖x‖ = R → 1 / 2 < ‖p.higgs x‖) :
    spatialFlux (normalized p) R + sphereCurrent (covariantCurrent (normalized p)) R / (4 * π) =
      sphereDegree p R := by
  have hn (x : Space) (hx : ‖x‖ = R) : ∀ᶠ y in 𝓝 x, ‖(normalized p).higgs y‖ = 1 := by
    filter_upwards [(hp.2.continuous.norm.tendsto x).eventually (lt_mem_nhds (hu x hx))] with y hy
    exact normalized_unit hy.le
  have he : (fun θ φ => (normalized p).higgs (R • sphere θ φ)) = direction p R := by
    funext θ φ
    exact normalized_higgs (hu _ (norm_radial_sphere hR.le θ φ)).le
  rw [flux_add_covariant_eq_degree (normalized_regular hp) hR hn, he, sphereDegree]

private theorem covariantCurrent_bound (hp : RegularFields p)
    {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 4, |Smooth.scale s| ≤ L ∧ |deriv Smooth.scale s| ≤ L)
    {x : Space} (hx : 1 / 2 < ‖p.higgs x‖ ∧ ‖p.higgs x‖ < 2) (i : Fin 3) :
    |covariantCurrent (normalized p) i x| ≤ ((9 * L) ^ 2 * (8 * π)) * spatialMass p x := by
  have h (j : Fin 3) :
      ‖spatialGradient (normalized p) j x‖ ^ 2 ≤ ((9 * L) ^ 2 * (8 * π)) * spatialMass p x := by
    have hu := weighted_gradient_bound hp (Smooth.scale_contDiff.of_le (by norm_num)) hx.2.le hL
      (hb _ ⟨sq_nonneg _, by nlinarith [hx.2, norm_nonneg (p.higgs x)]⟩) j
    apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gradient_sq_le_mass p j x) (sq_nonneg _)
  apply (det3_energy_bound (normalized_unit hx.1.le) _ _).trans
  linarith [h (cyclicNext i), h (cyclicPrev i)]

/-- Stała jest niezależna od promienia. Błąd mierzymy przez rzeczywistą
energię oryginalnego pola na sferze, łącznie z jakobianem. -/
theorem degree_error_control (hp : RegularFields p) (hv : Vacuum p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      |spatialFlux (normalized p) R - sphereDegree p R| ≤
        C * sphericalLayer (spatialMass p) R := by
  obtain ⟨L, hL, hb⟩ := Smooth.scale_bounds
  let K := (9 * L) ^ 2 * (8 * π)
  refine ⟨3 * K / (4 * π), by unfold K; positivity, ?_⟩
  filter_upwards [hv.on_spheres, eventually_gt_atTop (0 : ℝ)] with R hR hr
  have he := normalized_identity hp hr (fun x hx => (hR x hx).1)
  have hc := sphereCurrent_le_layer (J := covariantCurrent (normalized p))
    (f := fun x => K * spatialMass p x)
    (covariantCurrent_continuous (normalized_regular hp))
    (continuous_const.mul (spatialMass_continuous hp)) hr.le
    (fun i x hx => covariantCurrent_bound hp hL hb (hR x hx) i)
  rw [layer_const_mul] at hc
  rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 4 * π)]
  apply (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ 4 * π)).trans_eq
  ring

private theorem error_envelope (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) :
    ∃ E : Space → ℝ, Continuous E ∧ Integrable E ∧ (∀ x, 0 ≤ E x) ∧
      ∀ᶠ R : ℝ in atTop,
        |spatialFlux (normalized p) R - sphereDegree p R| ≤ sphericalLayer E R := by
  obtain ⟨C, hC, hc⟩ := degree_error_control hp hv
  refine ⟨fun x => C * spatialMass p x, continuous_const.mul (spatialMass_continuous hp),
    hi.const_mul _, fun x => mul_nonneg hC (spatialMass_nonnegative _ _), ?_⟩
  simpa only [layer_const_mul] using hc

/-- Wersja bez założeń topologicznych. Całki stopnia można przybliżyć do
granicy strumienia z dowolną dokładnością na dowolnie odległych sferach. -/
theorem degree_approaches_flux (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ R : ℝ in atTop, dist (fluxValue p) (sphereDegree p R) < ε := by
  obtain ⟨E, hc, hE, hn, he⟩ := error_envelope hp hi hv
  have ht := Metric.tendsto_nhds.mp (normalized_flux_tendsto hp hi hv) _ (half_pos hε)
  apply ((small_layers hc hE hn (half_pos hε)).and_eventually (he.and ht)).mono
  intro R hR
  apply (dist_triangle _ (spatialFlux (normalized p) R) _).trans_lt
  rw [dist_comm (fluxValue p), Real.dist_eq (spatialFlux (normalized p) R) (sphereDegree p R)]
  linarith [hR.1, hR.2.1, hR.2.2]

/-- Jeśli całka stopnia ma granicę, to granica ta wyznacza sektor SEED. -/
theorem fluxSector_of_degree_limit (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) (hq : Tendsto (sphereDegree p) atTop (𝓝 q)) :
    FluxSector q p := by
  obtain ⟨E, hc, hE, hn, he⟩ := error_envelope hp hi hv
  have ht := (normalized_flux_tendsto hp hi hv).sub hq
  have ha := eq_of_layer_control hc hE hn ht (q := 0) (by simpa only [sub_zero] using he)
  have hb : fluxValue p = q := sub_eq_zero.mp ha
  exact ⟨hp, hi, hb ▸ (show Tendsto (spatialFlux p) atTop (𝓝 (fluxValue p)) from
    spatialFlux_tendsto hp hi)⟩

/-- Główne połączenie z niezmienniczością homotopijną. Nie zakładamy
wartości strumienia ani jego granicy. -/
theorem fluxSector_of_degree (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) (hq : ∀ᶠ R : ℝ in atTop, sphereDegree p R = q) :
    FluxSector q p :=
  fluxSector_of_degree_limit hp hi hv (tendsto_const_nhds.congr' (EventuallyEq.symm hq))

/-- Niezależne połączenie z całkowitością. Domkniętość ℤ w ℝ pozwala uzyskać
istnienie sektora całkowitego nawet przed zastosowaniem stałości stopnia. -/
theorem integer_fluxSector (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) (hz : ∀ᶠ R : ℝ in atTop, ∃ k : ℤ, sphereDegree p R = (k : ℝ)) :
    ∃ k : ℤ, FluxSector (k : ℝ) p := by
  have hm : fluxValue p ∈ closure (Set.range ((↑) : ℤ → ℝ)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨R, hR, k, hk⟩ := ((degree_approaches_flux hp hi hv hε).and_eventually hz).exists
    exact ⟨sphereDegree p R, ⟨k, hk.symm⟩, hR⟩
  rw [Real.isClosed_range_intCast.closure_eq] at hm
  obtain ⟨k, hk⟩ := hm
  refine ⟨k, hp, hi, ?_⟩
  rw [hk]
  exact spatialFlux_tendsto hp hi

/-- Wersja dolnej granicy energetycznej z założeniem o stopniu zamiast o strumieniu. -/
theorem energy_ge_degree (hp : RegularFields p) (hi : Integrable (spatialMass p))
    (hv : Vacuum p) (hq : ∀ᶠ R : ℝ in atTop, sphereDegree p R = q) :
    |q| ≤ spatialEnergy p :=
  spatial_energy_lower (fluxSector_of_degree hp hi hv hq)

end SeedCore.V5.B3Flux

import SeedCore.V5.Monopole.B3FluxGeneral

/-!
# Drugie kryterium graniczne, bez założenia o całkowitej energii

Jeżeli B = O(r⁻²) i DΦ = o(r⁻¹) w nieskończoności przestrzennej, to strumień
i stopień mają różnicę dążącą do zera. Kryterium dotyczy rzeczywistych całek.
Do przynależności do sektora SEED konieczna jest ponadto skończona energia.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Kulombowskie ograniczenie pola magnetycznego, jednolite na sferach. -/
def CoulombBound (p : SpatialFields) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in cocompact Space, ∀ i : Fin 3,
    ‖x‖ ^ 2 * ‖spatialMagnetic p i x‖ ≤ C

/-- Zanik szybszy niż odwrotność promienia. -/
def GradientDecay (p : SpatialFields) : Prop :=
  ∀ i : Fin 3, Tendsto (fun x => ‖x‖ * ‖spatialGradient p i x‖) (cocompact Space) (𝓝 0)

/-- Zanik prądu w skali powierzchni wystarcza do zaniku jego strumienia. -/
theorem sphereCurrent_tendsto_zero {J : Current} (hJ : ∀ i, Continuous (J i))
    (hd : ∀ i, Tendsto (fun x => ‖x‖ ^ 2 * |J i x|) (cocompact Space) (𝓝 0)) :
    Tendsto (sphereCurrent J) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (24 * π)
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : ∀ᶠ x in cocompact Space, ∀ i, ‖x‖ ^ 2 * |J i x| < δ :=
    eventually_all.mpr fun i => (hd i).eventually (gt_mem_nhds hδ)
  filter_upwards [eventually_on_spheres hc, eventually_gt_atTop (0 : ℝ)] with R hc hR
  have hb (i : Fin 3) (x : Space) (hx : ‖x‖ = R) : |J i x| ≤ δ / R ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← hx]
    exact (hc x hx i).le
  have he := sphereCurrent_le_layer (J := J) (f := fun _ => δ / R ^ 2) hJ continuous_const hR.le hb
  rw [Real.dist_eq, sub_zero]
  apply he.trans_lt
  rw [sphericalLayer, integral_const, smul_eq_mul, sphere_measure]
  have hi : 3 * (R ^ 2 * (4 * π * (δ / R ^ 2))) = ε / 2 := by
    unfold δ
    field_simp
    ring
  exact hi.trans_lt (half_lt_self hε)

variable {p : SpatialFields}

private theorem normalized_gradient_decay (hp : RegularFields p) (hv : Vacuum p)
    (hd : GradientDecay p) : GradientDecay (normalized p) := by
  obtain ⟨L, hL, hb⟩ := Smooth.scale_bounds
  intro i
  have ht := (hd i).const_mul (9 * L)
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [hv.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with x hx
  have he := weighted_gradient_bound hp (Smooth.scale_contDiff.of_le (by norm_num)) hx.le hL
    (hb _ ⟨sq_nonneg _, by nlinarith [norm_nonneg (p.higgs x)]⟩) i
  rw [mul_left_comm (9 * L)]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg x)

private theorem covariant_decay (hp : RegularFields p) (hv : Vacuum p) (hd : GradientDecay p) :
    Tendsto (sphereCurrent (covariantCurrent (normalized p))) atTop (𝓝 0) := by
  apply sphereCurrent_tendsto_zero (covariantCurrent_continuous (normalized_regular hp))
  intro i
  have hn := normalized_gradient_decay hp hv hd
  have ht := (((hn (cyclicNext i)).pow 2).add ((hn (cyclicPrev i)).pow 2)).div_const 2
  norm_num at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [hv.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with x hx
  apply (mul_le_mul_of_nonneg_left (det3_energy_bound (normalized_unit (p := p) hx.le)
    (spatialGradient (normalized p) (cyclicNext i) x)
    (spatialGradient (normalized p) (cyclicPrev i) x)) (sq_nonneg ‖x‖)).trans_eq
  ring

private theorem current_difference_decay (hp : RegularFields p) (hv : Vacuum p)
    (hb : CoulombBound p) :
    Tendsto (sphereCurrent (spatialCurrent p - spatialCurrent (normalized p))) atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := hb
  have ht := (Smooth.scale_contDiff.continuous.tendsto (1 ^ 2)).comp (hv.pow 2)
  rw [Smooth.scale_sq (by norm_num), inv_one] at ht
  have hu := (((ht.const_sub 1).abs.const_mul C).mul hv)
  rw [sub_self, abs_zero, mul_zero, zero_mul] at hu
  apply sphereCurrent_tendsto_zero (J := spatialCurrent p - spatialCurrent (normalized p))
    (fun i => (spatialCurrent_contDiff hp i).continuous.sub
      (spatialCurrent_contDiff (normalized_regular hp) i).continuous)
  intro i
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hu
  filter_upwards [hc] with x hx
  simp only [Pi.sub_apply, normalized, weighted_current, ← one_sub_mul, abs_mul,
    Function.comp_apply]
  calc
    _ ≤ ‖x‖ ^ 2 * (|1 - Smooth.scale (‖p.higgs x‖ ^ 2)| *
        (‖spatialMagnetic p i x‖ * ‖p.higgs x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (abs_real_inner_le_norm _ _) (abs_nonneg _)) (sq_nonneg _)
    _ = ‖x‖ ^ 2 * ‖spatialMagnetic p i x‖ * |1 - Smooth.scale (‖p.higgs x‖ ^ 2)| *
        ‖p.higgs x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)) (norm_nonneg _)

/-- Poprawna wersja z warunkami punktowymi i jawnymi potęgami r. -/
theorem spatialFlux_sub_degree_of_rates (hp : RegularFields p) (hv : Vacuum p)
    (hb : CoulombBound p) (hd : GradientDecay p) :
    Tendsto (fun R => spatialFlux p R - sphereDegree p R) atTop (𝓝 0) := by
  have ht := ((current_difference_decay hp hv hb).sub (covariant_decay hp hv hd)).div_const (4 * π)
  rw [sub_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [hv.on_spheres, eventually_gt_atTop (0 : ℝ)] with R hu hR
  rw [sphereCurrent_sub (fun i => (spatialCurrent_contDiff hp i).continuous)
    (fun i => (spatialCurrent_contDiff (normalized_regular hp) i).continuous), sub_div, sub_div,
    ← normalized_identity hp hR (fun x hx => (hu x hx).1), spatialFlux, spatialFlux,
    sub_add_eq_sub_sub]

theorem spatialFlux_tendsto_of_rates (hp : RegularFields p) (hv : Vacuum p)
    (hb : CoulombBound p) (hd : GradientDecay p) {q : ℝ}
    (hq : Tendsto (sphereDegree p) atTop (𝓝 q)) :
    Tendsto (spatialFlux p) atTop (𝓝 q) := by
  have ht := (spatialFlux_sub_degree_of_rates hp hv hb hd).add hq
  simpa only [sub_add_cancel, zero_add] using ht

end SeedCore.V5.B3Flux

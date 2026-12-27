import SeedCore.V5.Monopole.B3FluxGeneral

/-!
# Dokładny wzór dla niezerowego Higgsa na jednej sferze

Wzór używa kierunku Φ / ‖Φ‖, bez ustalania progu na amplitudę. Gładkie
przedłużenie kierunku przez rdzeń służy wyłącznie dowodowi. Na sferze
i w jej otoczeniu zgadzają się zarówno wartości, jak i pochodne.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Koneksja A i właściwy kierunek Higgsa. Przy zerach Higgsa nie zakładamy
regularności takiej konfiguracji. -/
def directionField (p : SpatialFields) : SpatialFields := ⟨p.gauge, unitHiggs p⟩

/-- Różnica gęstości strumienia i stopnia po usunięciu rotacji. -/
def remainder (p : SpatialFields) (i : Fin 3) (x : Space) : ℝ :=
  ⟪spatialMagnetic p i x, p.higgs x - unitHiggs p x⟫ -
    covariantCurrent (directionField p) i x

variable {p : SpatialFields} {R : ℝ}

theorem unitHiggs_rescale (p : SpatialFields) {k : ℝ} (hk : 0 < k) :
    unitHiggs (weighted p (fun _ => k)) = unitHiggs p := by
  funext x
  simp only [unitHiggs, weighted, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]

private theorem rescale_on_sphere (hp : RegularFields p) (hR : 0 < R)
    (hu : ∀ x : Space, ‖x‖ = R → p.higgs x ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : Space, ‖x‖ = R →
      1 / 2 < ‖(weighted p (fun _ => k)).higgs x‖ := by
  have hs : (Metric.sphere (0 : Space) R).Nonempty :=
    ⟨R • sphere 0 0, by rw [Metric.mem_sphere, dist_zero_right, norm_radial_sphere hR.le]⟩
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hs hp.2.continuous.norm.continuousOn
  have hn := norm_pos_iff.mpr (hu y (by simpa [Metric.mem_sphere] using hy))
  refine ⟨‖p.higgs y‖⁻¹, inv_pos.mpr hn, fun x hx => ?_⟩
  have hxy : ‖p.higgs y‖ ≤ ‖p.higgs x‖ :=
    hmin (show x ∈ Metric.sphere (0 : Space) R by simpa [Metric.mem_sphere] using hx)
  change 1 / 2 < ‖‖p.higgs y‖⁻¹ • p.higgs x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hxy (inv_pos.mpr hn).le)
  rw [inv_mul_cancel₀ hn.ne']
  norm_num

/-- Właściwa tożsamość bez granicy i bez warunku energetycznego.
Dopuszcza również sfery, na których Higgs jest bardzo mały. -/
theorem spatialFlux_eq_degree_add_remainder (hp : RegularFields p) (hR : 0 < R)
    (hu : ∀ x : Space, ‖x‖ = R → p.higgs x ≠ 0) :
    spatialFlux p R = sphereDegree p R + sphereCurrent (remainder p) R / (4 * π) := by
  obtain ⟨k, hk, hlarge⟩ := rescale_on_sphere hp hR hu
  let q := weighted p (fun _ => k)
  let n := normalized q
  have hq : RegularFields q := weighted_regular hp contDiff_const
  have hn : RegularFields n := normalized_regular hq
  have hs : unitHiggs q = unitHiggs p := unitHiggs_rescale p hk
  have hd : sphereDegree q R = sphereDegree p R := by
    exact congrArg (fun f : Space → Space => degree (fun θ φ => f (R • sphere θ φ))) hs
  have hid := normalized_identity hq hR hlarge
  rw [hd] at hid
  have hc : sphereCurrent (remainder p) R =
      sphereCurrent (spatialCurrent p - spatialCurrent n - covariantCurrent n) R := by
    apply sphereCurrent_congr hR.le
    intro i x hx
    have hu' : n.higgs =ᶠ[𝓝 x] unitHiggs p := by
      filter_upwards [(hq.2.continuous.norm.tendsto x).eventually
        (lt_mem_nhds (hlarge x hx))] with y hy
      exact (normalized_higgs (p := q) hy.le).trans (congrFun hs y)
    have hgrad (j : Fin 3) :
        spatialGradient n j x = spatialGradient (directionField p) j x := by
      rw [spatialGradient, axisDeriv, hu'.fderiv_eq, hu'.self_of_nhds]
      rfl
    have hb : spatialMagnetic n i x = spatialMagnetic p i x := rfl
    simp only [Pi.sub_apply, remainder, spatialCurrent, covariantCurrent, hgrad, hb,
      hu'.self_of_nhds, inner_sub_right]
    rfl
  have h₁ (i : Fin 3) := (spatialCurrent_contDiff hp i).continuous
  have h₂ (i : Fin 3) := (spatialCurrent_contDiff hn i).continuous
  rw [hc, sphereCurrent_sub (J := spatialCurrent p - spatialCurrent n)
    (fun i => (h₁ i).sub (h₂ i)) (covariantCurrent_continuous hn),
    sphereCurrent_sub h₁ h₂, sub_div, sub_div]
  change spatialFlux n R + sphereCurrent (covariantCurrent n) R / (4 * π) = sphereDegree p R at hid
  unfold spatialFlux at hid ⊢
  linarith

/-- Jeżeli na jednej sferze moduł jest równy jedności i DΦ znika,
strumień jest na niej dokładnie stopniem. -/
theorem spatialFlux_eq_degree_of_unit_parallel (hp : RegularFields p) (hR : 0 < R)
    (hu : ∀ x : Space, ‖x‖ = R → ‖p.higgs x‖ = 1)
    (hg : ∀ i : Fin 3, ∀ x : Space, ‖x‖ = R → spatialGradient p i x = 0) :
    spatialFlux p R = sphereDegree p R := by
  have hl (x : Space) (hx : ‖x‖ = R) : 1 / 2 < ‖p.higgs x‖ := by rw [hu x hx]; norm_num
  have hn := normalized_identity hp hR hl
  have he : sphereCurrent (spatialCurrent p) R =
      sphereCurrent (spatialCurrent (normalized p)) R := by
    apply sphereCurrent_congr hR.le
    intro i x hx
    rw [spatialCurrent, spatialCurrent, normalized_higgs (hl x hx).le, unitHiggs, hu x hx,
      inv_one, one_smul]
    rfl
  have hz : sphereCurrent (covariantCurrent (normalized p)) R = sphereCurrent 0 R := by
    apply sphereCurrent_congr hR.le
    intro i x hx
    have hd (j : Fin 3) : spatialGradient (normalized p) j x = 0 := by
      rw [normalized, weighted_gradient hp (Smooth.scale_contDiff.of_le (by norm_num)), hg j x hx]
      simp
    simp [covariantCurrent, hd, det3_coords]
  rw [spatialFlux, ← he, hz] at hn
  simpa [sphereCurrent, spatialFlux] using hn

end SeedCore.V5.B3Flux

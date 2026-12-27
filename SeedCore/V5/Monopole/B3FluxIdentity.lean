import SeedCore.V5.Monopole.B3FluxMeasure
import SeedCore.V5.Monopole.B3FluxCurl
import SeedCore.V5.Monopole.B3FluxWeights

/-!
# Dokładna tożsamość na skończonej sferze

Najpierw identyfikujemy prąd stopnia w bazie kartezjańskiej z jego cofnięciem
w kątach. Następnie rozkładamy krzywiznę i usuwamy rotację. Na sferze
pozostaje jawny błąd kwadratowy w pochodnych kowariantnych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B3Flux

open SeedCore.L5_BPSHedgehog SeedCore.L5_BPSConnection SeedCore.L5_BPSMinimum3D
open Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

/-- Prąd wyznaczony przez zwykłe pochodne kierunku. -/
def degreeCurrent (n : Space → Space) (i : Fin 3) (x : Space) : ℝ :=
  det3 (n x) (axisDeriv (cyclicNext i) n x) (axisDeriv (cyclicPrev i) n x)

/-- Prąd wyznaczony przez pochodne kowariantne. -/
def covariantCurrent (p : SpatialFields) (i : Fin 3) (x : Space) : ℝ :=
  det3 (p.higgs x) (spatialGradient p (cyclicNext i) x) (spatialGradient p (cyclicPrev i) x)

/-- Potencjał rzeczywisty pojawiający się w rozkładzie krzywizny. -/
def potential (p : SpatialFields) (i : Fin 3) (x : Space) : ℝ :=
  ⟪p.gauge i x, p.higgs x⟫

private theorem det3_continuous {n u v : Space → Space}
    (hn : Continuous n) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => det3 (n x) (u x) (v x)) := by
  simp only [det3_coords]
  fun_prop

theorem degreeCurrent_continuous {n : Space → Space} (hn : ContDiff ℝ 1 n) (i : Fin 3) :
    Continuous (degreeCurrent n i) :=
  det3_continuous hn.continuous
    ((hn.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((hn.continuous_fderiv one_ne_zero).clm_apply continuous_const)

theorem covariantCurrent_continuous {p : SpatialFields} (hp : RegularFields p) (i : Fin 3) :
    Continuous (covariantCurrent p i) :=
  det3_continuous hp.2.continuous (spatialGradient_continuous hp _) (spatialGradient_continuous hp _)

theorem potential_contDiff {p : SpatialFields} (hp : RegularFields p) (i : Fin 3) :
    ContDiff ℝ 1 (potential p i) :=
  ((hp.1 i).of_le (by norm_num)).inner ℝ hp.2

/-- Łańcuchowa postać cofnięcia 2-formy, łącznie z biegunami. -/
theorem degree_pullback {n : Space → Space} (hn : ContDiff ℝ 1 n) (R θ φ : ℝ) :
    det3 (n (R • sphere θ φ))
      (deriv (fun t => n (R • sphere t φ)) θ)
      (deriv (fun t => n (R • sphere θ t)) φ) =
    R ^ 2 * (sin θ * ∑ i : Fin 3, sphere θ φ i * degreeCurrent n i (R • sphere θ φ)) := by
  have hd := (hn.differentiable one_ne_zero (R • sphere θ φ)).hasFDerivAt
  have dt : HasDerivAt (fun t => n (R • sphere t φ))
      (fderiv ℝ n (R • sphere θ φ) (R • thetaVec θ φ)) θ :=
    hd.comp_hasDerivAt θ ((sphere_hasDerivAt_theta θ φ).const_smul R)
  have dp : HasDerivAt (fun t => n (R • sphere θ t))
      (fderiv ℝ n (R • sphere θ φ) (R • phiVec θ φ)) φ :=
    hd.comp_hasDerivAt φ ((sphere_hasDerivAt_phi θ φ).const_smul R)
  rw [dt.deriv, dp.deriv, map_smul, map_smul, det3_smul, det3_pullback, sphere_cross]
  simp only [degreeCurrent, axisDeriv, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Ta sama liczba w definicjach `degree` i `sphereCurrent`. -/
theorem sphereCurrent_degree {n : Space → Space} (hn : ContDiff ℝ 1 n) (R : ℝ) :
    sphereCurrent (degreeCurrent n) R / (4 * π) =
      degree (fun θ φ => n (R • sphere θ φ)) := by
  rw [sphereCurrent_param (degreeCurrent_continuous hn), degree]
  simp only [degree_pullback hn, intervalIntegral.integral_const_mul]
  ring

variable {p : SpatialFields}

private theorem unit_axis_normal (hp : RegularFields p) {x : Space}
    (hu : ∀ᶠ y in 𝓝 x, ‖p.higgs y‖ = 1) (i : Fin 3) :
    ⟪p.higgs x, axisDeriv i p.higgs x⟫ = 0 := by
  have hc : (fun y => ‖p.higgs y‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hu] with y hy
    rw [hy, one_pow]
  have he := axis_norm_sq hp.2 i x
  unfold axisDeriv at he
  rw [hc.fderiv_eq] at he
  simp only [fderiv_const_apply, zero_apply] at he
  unfold axisDeriv
  linarith

private theorem potential_axis (hp : RegularFields p) (j k : Fin 3) (x : Space) :
    axisDeriv j (potential p k) x = ⟪p.gauge k x, axisDeriv j p.higgs x⟫ +
      ⟪axisDeriv j (p.gauge k) x, p.higgs x⟫ := by
  have hd := ((hp.1 k).differentiable (by norm_num) x).hasFDerivAt.inner
    ℝ (hp.2.differentiable one_ne_zero x).hasFDerivAt
  unfold potential axisDeriv
  rw [hd.fderiv]
  rfl

/-- Punktowa postać tożsamości 't Hoofta dla pola jednostkowego w otoczeniu x. -/
theorem tHooft_identity (hp : RegularFields p) {x : Space}
    (hu : ∀ᶠ y in 𝓝 x, ‖p.higgs y‖ = 1) (i : Fin 3) :
    spatialCurrent p i x = curl (potential p) i x + degreeCurrent p.higgs i x -
      covariantCurrent p i x := by
  rw [curl, potential_axis hp, potential_axis hp]
  exact tHooft_algebra hu.self_of_nhds (unit_axis_normal hp hu (cyclicNext i))
    (unit_axis_normal hp hu (cyclicPrev i)) (p.gauge (cyclicNext i) x)
    (p.gauge (cyclicPrev i) x) (axisDeriv (cyclicNext i) (p.gauge (cyclicPrev i)) x)
    (axisDeriv (cyclicPrev i) (p.gauge (cyclicNext i)) x)

/-- Strumień przez ustaloną sferę. Nie ma warunku skończonej energii
ani przejścia do granicy. Wystarcza jednostkowość na otoczeniu tej sfery. -/
theorem flux_add_covariant_eq_degree (hp : RegularFields p) {R : ℝ} (hR : 0 < R)
    (hu : ∀ x : Space, ‖x‖ = R → ∀ᶠ y in 𝓝 x, ‖p.higgs y‖ = 1) :
    spatialFlux p R + sphereCurrent (covariantCurrent p) R / (4 * π) =
      degree (fun θ φ => p.higgs (R • sphere θ φ)) := by
  have ha := curl_continuous (potential_contDiff hp)
  have hd := degreeCurrent_continuous hp.2
  have he : sphereCurrent (spatialCurrent p) R =
      sphereCurrent (curl (potential p) + degreeCurrent p.higgs - covariantCurrent p) R :=
    sphereCurrent_congr hR.le (fun i x hx => tHooft_identity hp (hu x hx) i)
  rw [sphereCurrent_sub (J := curl (potential p) + degreeCurrent p.higgs)
    (fun i => (ha i).add (hd i)) (covariantCurrent_continuous hp),
    sphereCurrent_add ha hd, sphereCurrent_curl_zero (potential_contDiff hp) hR, zero_add] at he
  rw [spatialFlux, he, ← add_div, sub_add_cancel, sphereCurrent_degree hp.2]

end SeedCore.V5.B3Flux

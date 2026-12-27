import SeedCore.V5.FaceFlux.JacBBalance
import SeedCore.V5.FaceFlux.JacBOrbit
import SeedCore.V5.FaceFlux.JacBSystem

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace SeedCore.V5.JacB

open SeedCore.V5.B1YM
open SeedCore.V5.B1YM.Tilt
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped Matrix.Norms.Frobenius
open Filter Topology
open SeedCore.L5_EmbeddedJRMaxwell (derivative_prod_iff)

/-! Kontrprzykład także na zerowym poziomie dowolnej różniczkowalnej
poprawki R(B) do nieabelowego Gaussa. Dopuszczamy też zależność R od łączy U,
gdyż przy E = 0 zarówno B, jak i U mają zerową pochodną. R może sprzęgać różne węzły.
Równania Faradaya i siły pozostają niezmienione. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def corrected (R : Links n × Faces n → Scalar n) (s : Phase n) (B : Faces n) (x : Sites n) : Mat2 :=
  gauss s x + (R (s.1.1, B) x).val

def correctedLaw (R : Links n × Faces n → Scalar n) (s : Phase n) (B : Faces n) : Prop :=
  ∀ x, corrected R s B x = 0

/-- Przy E = 0 równania U i B wymuszają U' = B' = 0. -/
theorem correction_rate_zero {c : Couplings} {r : Side} {κ : ℝ} {s : Phase n}
    {hs : Physical s} {B : Faces n} {z : ℝ → Phase n} {b : ℝ → Faces n}
    (hi : InitialRate c r κ hs B z b) (he : s.2.1 = 0) {R : Links n × Faces n → Scalar n}
    (hR : DifferentiableAt ℝ R (s.1.1, B)) :
    HasDerivAt (fun t => R ((z t).1.1, b t)) 0 0 := by
  obtain ⟨hz, hb, _, hv, hd⟩ := hi
  rw [he, curl_zero, smul_zero] at hd
  rw [velocity_apply, coupled_config] at hv
  have hl : HasDerivAt (fun t => (z t).1.1) 0 0 := by
    refine (((derivative_prod_iff _ _ _).mp ((derivative_prod_iff _ _ _).mp hv).1).1).congr_deriv ?_
    funext d y
    simp [he, linkSpeed]
  have h : HasDerivAt (fun t => ((z t).1.1, b t)) 0 0 := hl.prodMk hd
  have hr : DifferentiableAt ℝ R ((z 0).1.1, b 0) := by rw [hz, hb]; exact hR
  exact (hr.hasFDerivAt.comp_hasDerivAt 0 h).congr_deriv (map_zero _)

theorem corrected_rate {c : Couplings} {r : Side} {κ : ℝ} {s : Phase n}
    {hs : Physical s} {z : ℝ → Phase n} {b : ℝ → Faces n} {x : Sites n}
    (hi : InitialRate c r κ hs (singleFace x) z b) (he : s.2.1 = 0)
    (hu : s.1.1 = tilted n) {R : Links n × Faces n → Scalar n}
    (hR : DifferentiableAt ℝ R (tilted n, singleFace x)) :
    HasDerivAt (fun t => trPair (corrected R (z t) (b t) x) axisX.val)
      (κ * (orientation r * (-2))) 0 := by
  rw [← hu] at hR
  have hr := hasDerivAt_pi.mp (correction_rate_zero hi he hR) x
  have hr' : HasDerivAt (fun t => trPair (R ((z t).1.1, b t) x).val axisX.val) 0 0 := by
    simp only [trPair_comm _ axisX.val]
    refine ((colorMetric axisX).hasFDerivAt.comp_hasDerivAt 0 hr).congr_deriv ?_
    exact map_zero _
  obtain ⟨hz, _, hv, hd, _⟩ := hi
  subst s
  have hg := momentum_map_rate hv hd (localProbe x)
  rw [coupled_gauss, orbit_signal r hs hu x] at hg
  have local_eq : (fun t => testGauss (z t) (localProbe x)) =
      fun t => trPair (gauss (z t) x) axisX.val :=
    funext fun t => testGauss_local (z t) x axisX
  rw [local_eq] at hg
  simp only [corrected, trPair_add_left]
  exact (hg.add hr').congr_deriv (add_zero _)

private theorem punctured_departure {f : ℝ → ℝ} {d : ℝ} (h₀ : f 0 = 0)
    (hd : HasDerivAt f d 0) (hn : d ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := by
  filter_upwards [hd.tendsto_slope.eventually (eventually_ne_nhds hn)] with t ht
  intro he
  apply ht
  simp [slope_def_field, he, h₀]

/-- Dla każdego R(U,B) istnieje stan na przesuniętym więzie, z którego
każda krzywa o przepisanej pochodnej natychmiast wychodzi poza ten więz.
Podajemy też istnienie takich krzywych. Nie zakładamy istnienia przepływu. -/
theorem no_link_face_counterterm (c : Couplings) (r : Side) {κ : ℝ} (hκ : κ ≠ 0)
    (x : Sites n) (R : Links n × Faces n → Scalar n) (hR : DifferentiableAt ℝ R (tilted n, singleFace x)) :
    ∃ (s : Phase n) (hs : Physical s),
      s.1.1 = tilted n ∧ s.2.1 = 0 ∧ s.1.2.2 = 0 ∧ correctedLaw R s (singleFace x) ∧
      (∃ z b, InitialRate c r κ hs (singleFace x) z b) ∧
      ∀ z b, InitialRate c r κ hs (singleFace x) z b →
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), corrected R (z t) (b t) x ≠ 0 := by
  obtain ⟨s, hs, hu, he, hv, hl⟩ := balanced_state (tilted n) tilted_su2 (R (tilted n, singleFace x))
  rw [← hu] at hl
  refine ⟨s, hs, hu, he, hv, hl, initialRate_exists c r κ hs _, ?_⟩
  intro z b hi
  have hd := corrected_rate hi he hu hR
  have h₀ : trPair (corrected R (z 0) (b 0) x) axisX.val = 0 := by
    rw [hi.1, hi.2.1, corrected, hl x]
    simp [trPair]
  have hn := mul_ne_zero hκ (mul_ne_zero (orientation_ne_zero r) (by norm_num : (-2 : ℝ) ≠ 0))
  filter_upwards [punctured_departure h₀ hd hn] with t ht
  intro hh
  apply ht
  simp [hh, trPair]

private theorem differentiable_second {X Y Z : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (x : X) {y : Y} {f : Y → Z} (h : DifferentiableAt ℝ f y) :
    DifferentiableAt ℝ (f ∘ Prod.snd : X × Y → Z) (x, y) :=
  h.comp (x, y) differentiableAt_snd

/-- W szczególności nie działa żadna różniczkowalna poprawka od samego B. -/
theorem no_B_counterterm (c : Couplings) (r : Side) {κ : ℝ} (hκ : κ ≠ 0)
    (x : Sites n) (R : Faces n → Scalar n) (hR : DifferentiableAt ℝ R (singleFace x)) :
    ∃ (s : Phase n) (hs : Physical s),
      s.1.1 = tilted n ∧ s.2.1 = 0 ∧ s.1.2.2 = 0 ∧
      correctedLaw (R ∘ Prod.snd) s (singleFace x) ∧
      (∃ z b, InitialRate c r κ hs (singleFace x) z b) ∧
      ∀ z b, InitialRate c r κ hs (singleFace x) z b →
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), corrected (R ∘ Prod.snd) (z t) (b t) x ≠ 0 :=
  no_link_face_counterterm c r hκ x (R ∘ Prod.snd)
    (differentiable_second (tilted n) hR)

end SeedCore.V5.JacB

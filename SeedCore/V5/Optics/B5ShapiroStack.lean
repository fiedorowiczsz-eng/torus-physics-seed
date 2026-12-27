import SeedCore.V5.Optics.B5ShapiroResponse
import SeedCore.V5.Optics.B5ShapiroDelay

/-!
Czas grupowy to pochodna fazy transmisji względem częstości. Liczymy
odpowiedź tego czasu na zmianę wag całego stosu w punkcie próżniowym.
W rachunku pozostają wszystkie składniki odbite.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_WeakFieldOpticsIntegrals

variable {w : ℝ}

/-- Nadwyżka czasu względem propagacji w próżni, w konwencji SEED. -/
def excessDelay (L : List Layer) (w t : ℝ) : ℝ :=
  deriv (fun z => excessPhase L z t) w

/-- Wersja dla częstości odczytanej z fazy kroku. -/
def yeeExcessDelay (L : List Layer) (dt Ω t : ℝ) : ℝ :=
  deriv (fun z => excessPhase L (calibrated dt z) t) Ω

theorem excessDelay_zero (hw : OpenBand w) (L : List Layer) : excessDelay L w 0 = 0 := by
  have he : (fun z => excessPhase L z 0) =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
    filter_upwards [hw.near] with z hz
    simp [excessPhase, relative_zero hz]
  exact ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq he).deriv

theorem phaseRate_derivative (hw : OpenBand w) :
    HasDerivAt phaseRate ((clockCos 1 w) ^ 3)⁻¹ w := by
  have hp := clockCos_pos hw.propagating
  rw [clockCos_eq, one_mul] at hp
  have hr := Real.sqrt_pos.mp hp
  have hi : HasDerivAt (fun z : ℝ => 1 - (z / 2) ^ 2) (-(w / 2)) w := by
    refine ((((hasDerivAt_id' w).div_const 2).pow 2).const_sub 1).congr_deriv ?_
    ring
  unfold phaseRate
  simp_rw [clockCos_eq, one_mul]
  refine ((hasDerivAt_id' w).div (hi.sqrt hr.ne') hp.ne').congr_deriv ?_
  have hsq := Real.sq_sqrt hr.le
  have he (r : ℝ) (hp' : 0 < r) (hs : r ^ 2 = 1 - (w / 2) ^ 2) :
      (1 * r - w * (-(w / 2) / (2 * r))) / r ^ 2 = (r ^ 3)⁻¹ := by
    field_simp
    linarith
  exact he _ hp hsq

/-- Pochodna faktycznego opóźnienia grupowego, a więc najpierw pochodna
fazy po częstości, następnie po sile zaburzenia. -/
theorem stack_delay_derivative (hw : OpenBand w) (L : List Layer) :
    HasDerivAt (excessDelay L w) (((clockCos 1 w) ^ 3)⁻¹ * contrast L) 0 := by
  apply swap_derivatives (x := w) (y := 0) (F := fun z => excessPhase L z.1 z.2)
    (excessPhase_smooth hw L)
  refine ((phaseRate_derivative hw).mul_const (contrast L)).congr_of_eventuallyEq ?_
  filter_upwards [hw.near] with z hz
  exact (excessPhase_derivative hz L).deriv

theorem delay_change_clock {g : ℝ → ℝ} {Ω v : ℝ} (hg : HasDerivAt g v Ω)
    (hw : OpenBand (g Ω)) (L : List Layer) :
    HasDerivAt (fun t => deriv (fun z => excessPhase L (g z) t) Ω)
      (((clockCos 1 (g Ω)) ^ 3)⁻¹ * contrast L * v) 0 := by
  refine ((stack_delay_derivative hw L).mul_const v).congr_of_eventuallyEq ?_
  have hz : ContinuousAt (fun t : ℝ => (g Ω, t)) 0 := by fun_prop
  filter_upwards [hz.eventually ((excessPhase_smooth hw L).eventually (by simp))] with t hs
  have hd : DifferentiableAt ℝ (fun z => excessPhase L z t) (g Ω) :=
    (hs.differentiableAt two_ne_zero).comp (f := fun z : ℝ => (z, t))
      (g := fun a : ℝ × ℝ => excessPhase L a.1 a.2) (g Ω)
      (show DifferentiableAt ℝ (fun z => (z, t)) (g Ω) by fun_prop)
  exact (hd.hasDerivAt.comp Ω hg).deriv

theorem vacuum_open {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0) :
    OpenBand (omega 1 k) :=
  ⟨by unfold omega; positivity, spatial_band hc⟩

/-- Ten sam współczynnik L7b dla stosu i dla symbolu jednorodnej kolumny. -/
theorem stack_shapiro {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0)
    (L : List Layer) :
    HasDerivAt (excessDelay L (omega 1 k)) (deriv (groupSlow k) 1 * contrast L) 0 := by
  have h := stack_delay_derivative (vacuum_open hc hs) L
  rw [clockCos_vacuum hc] at h
  rw [(shapiro_group_index_derivative hc).deriv]
  exact h

theorem stack_phase {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0)
    (L : List Layer) :
    HasDerivAt (fun t => excessPhase L (omega 1 k) t / omega 1 k)
      (deriv (phaseSlow k) 1 * contrast L) 0 := by
  have hw := vacuum_open hc hs
  refine ((excessPhase_derivative hw L).div_const (omega 1 k)).congr_deriv ?_
  rw [phaseRate, clockCos_vacuum hc, (shapiro_phase_index_derivative hc hs).deriv]
  have hn := hw.active
  field_simp

theorem stack_shapiro_yee {dt k : ℝ} (ht : dt ≠ 0)
    (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0) (hb : |dt * omega 1 k / 2| < 1)
    (L : List Layer) :
    HasDerivAt (yeeExcessDelay L dt (yeeOmega dt 1 k))
      (deriv (yeeGroupSlow dt k) 1 * contrast L) 0 := by
  have hh : OpenBand (calibrated dt (yeeOmega dt 1 k)) := by
    rw [calibrated_yee ht hb.le]
    exact vacuum_open hc hs
  refine (delay_change_clock (calibrated_derivative dt _ ht) hh L).congr_deriv ?_
  rw [calibrated_yee ht hb.le, clockCos_vacuum hc, (yee_shapiro_group_index_derivative ht hc hb).deriv,
    yeeOmega, mul_div_cancel₀ _ ht, ← clockCos]
  ring

/-- Warstwy o wskaźnikach z pełnej metryki optycznej. -/
theorem metric_stack_delay {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0)
    (γ : ℝ) (Φ : List ℝ) :
    HasDerivAt (excessDelay (Φ.map (metricLayer γ)) (omega 1 k))
      (((cos (k / 2)) ^ 3)⁻¹ * (-(1 + γ) * Φ.sum)) 0 := by
  have h := stack_shapiro hc hs (Φ.map (metricLayer γ))
  rwa [(shapiro_group_index_derivative hc).deriv, metric_contrast] at h

def radialStack (γ GM b : ℝ) (xs : List ℝ) : List Layer :=
  xs.map (fun x => metricLayer γ (-GM / √(x ^ 2 + b ^ 2)))

theorem radial_contrast (γ GM b : ℝ) (xs : List ℝ) :
    contrast (radialStack γ GM b xs) = (xs.map (shapiroIntegrand γ GM b)).sum := by
  have hh := metric_contrast γ (xs.map fun x => -GM / √(x ^ 2 + b ^ 2))
  rw [List.map_map] at hh
  refine hh.trans ?_
  clear hh
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, ih]
    unfold shapiroIntegrand
    ring

/-- Każdy punkt oznacza jedną komórkę o długości jednostkowej.
Po zróżniczkowaniu fazy transmitancji pojawia się suma dokładnie tego
jądra Shapiro, którego używa SEED w całce słabego pola. -/
theorem radial_stack_delay {k : ℝ} (hc : 0 < cos (k / 2)) (hs : sin (k / 2) ≠ 0)
    (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (xs : List ℝ) :
    (∀ x ∈ xs, 0 < √(x ^ 2 + b ^ 2)) ∧
    HasDerivAt (excessDelay (radialStack γ GM b xs) (omega 1 k))
      (((cos (k / 2)) ^ 3)⁻¹ * (xs.map (shapiroIntegrand γ GM b)).sum) 0 := by
  refine ⟨fun x _ => by positivity, ?_⟩
  have h := stack_shapiro hc hs (radialStack γ GM b xs)
  rwa [(shapiro_group_index_derivative hc).deriv, radial_contrast] at h

end SeedCore.V5.B5Shapiro

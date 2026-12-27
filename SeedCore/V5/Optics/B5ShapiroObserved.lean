import SeedCore.V5.Optics.B5ShapiroSensor
import SeedCore.V5.Optics.B5ShapiroLimit
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
Czynnik Shapiro bezpośrednio z fazy odtworzonej z dwóch odczytów
`opticalYeeStep`. Ośrodek i próżnia są mierzone w tej samej geometrii.
Pochodne częstości dotyczą rodziny danych monochromatycznych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology ComplexConjugate
open SeedCore.L5_WeakFieldOpticsIntegrals

/-- Transmitancja obliczona przy użyciu pól 3D po `j` krokach. -/
def observedT (N : ℕ) [NeZero N] (dt : ℝ) (r j : ℕ) (L : List (ℝ × ℝ)) (w : ℝ) : ℂ :=
  (conj (measuredScatter N dt w L r j).1)⁻¹

def observedPhase (N : ℕ) [NeZero N] (dt : ℝ) (r j : ℕ) (L : List Layer) (w t : ℝ) : ℝ :=
  Complex.arg (observedT N dt r j (weights L t) w / observedT N dt r j (weights L 0) w)

def observedDelay (N : ℕ) [NeZero N] (dt : ℝ) (r j : ℕ) (L : List Layer) (w t : ℝ) : ℝ :=
  deriv (fun z => observedPhase N dt r j L z t) w

def observedYeeDelay (N : ℕ) [NeZero N] (dt : ℝ) (r j : ℕ) (L : List Layer) (Ω t : ℝ) : ℝ :=
  deriv (fun z => observedPhase N dt r j L (calibrated dt z) t) Ω

variable {N : ℕ} [NeZero N] {dt w : ℝ} {r j : ℕ} {L : List Layer}

/-- Zmiana jednostek w definicji opóźnienia jest dokładną regułą
łańcuchową dla obserwowanej fazy. -/
theorem observed_clock_rescale (h Ω t : ℝ) :
    deriv (fun z => observedPhase N dt r j L (calibrated dt (h * z)) t) Ω =
      h * observedYeeDelay N dt r j L (h * Ω) t :=
  deriv_comp_mul_left h (fun u => observedPhase N dt r j L (calibrated dt u) t) Ω

theorem observedPhase_eq (hw : OpenBand w) (ht : |dt * w / 2| < 1)
    (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) {t : ℝ}
    (hL : ∀ z ∈ weights L t, 0 < z.1 ∧ 0 < z.2) :
    observedPhase N dt r j L w t = excessPhase L w t := by
  have hzero := (positive_near_vacuum L).self_of_nhds
  have hT (a : ℝ) (ha : ∀ z ∈ weights L a, 0 < z.1 ∧ 0 < z.2) :
      observedT N dt r j (weights L a) w = transmission w (weights L a) := by
    have hlen : (weights L a).length = L.length := by simp [weights]
    rw [observedT, measuredScatter_eq hw ht ha r j (by rwa [hlen]) (by rwa [hlen]), transmission]
  rw [observedPhase, hT t hL, hT 0 hzero, excessPhase, relative]

/-- Lokalna zgodność w obu parametrach uprawnia do różniczkowania pomiaru.
Nie jest potrzebne założenie o postaci współczynnika fazowego. -/
theorem observed_deriv_eq {g : ℝ → ℝ} {Ω : ℝ} (hg : ContinuousAt g Ω)
    (hw : OpenBand (g Ω)) (ht : |dt * g Ω / 2| < 1)
    (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) :
    (fun t => deriv (fun z => observedPhase N dt r j L (g z) t) Ω) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => deriv (fun z => excessPhase L (g z) t) Ω) := by
  have hc : ContinuousAt (fun z => |dt * g z / 2|) Ω := ((hg.const_mul dt).div_const 2).abs
  filter_upwards [positive_near_vacuum L] with t hL
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hg.eventually hw.near, hc.eventually_lt continuousAt_const ht] with z hz ht'
  exact observedPhase_eq hz ht' hl hr hL

/-- Czas fazowy, grupowy SEED i grupowy w jednostkach kroku z tego
samego pomiaru. Kontrast wynika wyłącznie z pochodnych wejściowych wag. -/
theorem observed_shapiro {k : ℝ} (hd : dt ≠ 0) (hc : 0 < cos (k / 2))
    (hs : sin (k / 2) ≠ 0) (ht : |dt * omega 1 k / 2| < 1)
    (hl : j ≤ L.length + r) (hr : L.length + r + 1 + j < N) :
    HasDerivAt (fun t => observedPhase N dt r j L (omega 1 k) t / omega 1 k)
      ((cos (k / 2))⁻¹ * contrast L) 0 ∧
    HasDerivAt (observedDelay N dt r j L (omega 1 k))
      (((cos (k / 2)) ^ 3)⁻¹ * contrast L) 0 ∧
    HasDerivAt (observedYeeDelay N dt r j L (yeeOmega dt 1 k))
      (clockCos dt (omega 1 k) * ((cos (k / 2)) ^ 3)⁻¹ * contrast L) 0 := by
  have hw := vacuum_open hc hs
  have hg := calibrated_yee hd ht.le
  rw [← (yee_shapiro_group_index_derivative hd hc ht).deriv,
    ← (shapiro_group_index_derivative hc).deriv,
    ← (shapiro_phase_index_derivative hc hs).deriv]
  refine ⟨(stack_phase hc hs L).congr_of_eventuallyEq ?_,
    (stack_shapiro hc hs L).congr_of_eventuallyEq ?_,
    (stack_shapiro_yee hd hc hs ht L).congr_of_eventuallyEq ?_⟩
  · filter_upwards [positive_near_vacuum L] with t hL
    rw [observedPhase_eq hw ht hl hr hL]
  · exact observed_deriv_eq (g := fun z => z) continuousAt_id hw ht hl hr
  · exact observed_deriv_eq (calibrated_derivative dt (yeeOmega dt 1 k) hd).continuousAt
      (by rwa [hg]) (by rwa [hg]) hl hr

/-- Okres `N + 2j + 2` starcza na pomiar po dowolnie zadanej liczbie kroków.
Położenie pierwszego czujnika to `N + j`, drugiego `N + j + 1`. -/
def observedRadial (γ GM b L dt k : ℝ) (j N : ℕ) : ℝ :=
  let layers := radialStack γ GM b (radialNodes L N)
  2 * L / N * deriv (observedYeeDelay (N + j + j + 2) dt j j layers (yeeOmega dt 1 k)) 0

theorem observedRadial_eq {k : ℝ} (hd : dt ≠ 0) (hc : 0 < cos (k / 2))
    (hs : sin (k / 2) ≠ 0) (ht : |dt * omega 1 k / 2| < 1)
    (γ GM b L : ℝ) (j : ℕ) {M : ℕ} (hm : 0 < M) :
    observedRadial γ GM b L dt k j M = scaledYeeDelay γ GM b L dt k M := by
  let layers := radialStack γ GM b (radialNodes L M)
  have he : layers.length = M := by simp [layers, radialStack, radialNodes_length L hm]
  have h := (observed_shapiro (N := M + j + j + 2) (L := layers) (r := j) (j := j)
    hd hc hs ht (by omega) (by omega)).2.2.deriv
  change 2 * L / M * deriv
    (observedYeeDelay (M + j + j + 2) dt j j layers (yeeOmega dt 1 k)) 0 = _
  rw [h, scaledYeeDelay_eq hd hc hs ht]
  unfold layers
  rw [radial_contrast]
  ring

/-- Pierwsza wariacja opóźnienia z odczytów na torusie 3D zbiega
do całki SEED. Odczyty można wykonywać po zmiennej liczbie kroków. -/
theorem observed_low_frequency_limit (hd : dt ≠ 0) (γ GM : ℝ)
    {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 0)) (hs : ∀ᶠ M in atTop, sin (k M / 2) ≠ 0)
    (j : ℕ → ℕ) :
    Tendsto (fun M => observedRadial γ GM b L dt (k M) (j M) M) atTop
      (𝓝 (shapiroIntegral γ GM b L)) := by
  have hc : ContinuousAt (fun z : ℝ => cos (z / 2)) 0 := by fun_prop
  have ht : ContinuousAt (fun z : ℝ => |dt * omega 1 z / 2|) 0 := by unfold omega; fun_prop
  refine (yee_low_frequency_limit hd γ GM hb hL hk hs).congr' ?_
  have hp : ∀ᶠ M in atTop, 0 < cos (k M / 2) :=
    hk.eventually (continuousAt_const.eventually_lt hc (by norm_num))
  have hq : ∀ᶠ M in atTop, |dt * omega 1 (k M) / 2| < 1 :=
    hk.eventually (ht.eventually_lt continuousAt_const (by norm_num [omega]))
  filter_upwards [hp, hq, hs, eventually_gt_atTop 0] with M h1 h2 h3 h4
  exact (observedRadial_eq hd h1 h3 h2 γ GM b L (j M) h4).symm

end SeedCore.V5.B5Shapiro

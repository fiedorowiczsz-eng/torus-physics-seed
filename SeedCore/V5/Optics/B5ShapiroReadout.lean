import SeedCore.V5.Optics.B5ShapiroProbe
import SeedCore.V5.Optics.B5ShapiroThreeClock

/-!
Czynnik Shapiro bezpośrednio jako granica ilorazów odczytów dyskretnych.
Wystarczą trzy sąsiednie liczby falowe i cztery próby po jednym kroku.
Przy wzroście okresu nie zmieniamy ani kroku czasowego, ani nośnej.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_DiscreteOpticalInvariants

/-- Kontrola dziedzin, zgodności nośnych i niezerowych mianowników. -/
structure ProbeData.Valid (z : ProbeData) (dt : ℝ) : Prop where
  separate : z.spacing ≠ 0
  positive : 0 < z.index
  changed : z.index ≠ 1
  matched : z.medium.1 = z.vacuum.1
  carrier : 0 < z.vacuum.1 ∧ |dt * z.vacuum.1 / 2| < 1
  sideVac : 0 < z.vacuum.2 ∧ |dt * z.vacuum.2 / 2| < 1
  sideMat : 0 < z.medium.2 ∧ |dt * z.medium.2 / 2| < 1
  leftSeed : z.left id ≠ 0
  rightSeed : z.right id ≠ 0
  leftYee : z.left (readClock dt) ≠ 0
  rightYee : z.right (readClock dt) ≠ 0

def symbolData (k l : ℝ) : ProbeData :=
  ⟨l - k, tuned k l, (omega 1 k, omega 1 l), (omega 1 k, nextFrequency k l)⟩

variable {N : ℕ} [NeZero N] {m : ℤ} {dt k : ℝ}

theorem symbolData_valid (hd : dt ≠ 0) (hs : 0 < omega 1 k) (hc : 0 < cos (k / 2))
    (ht : |dt * omega 1 k / 2| < 1) :
    ∀ᶠ l in 𝓝[≠] k, (symbolData k l).Valid dt := by
  filter_upwards [self_mem_nhdsWithin, three_valid hs hc, three_bands hs.ne' ht] with l hl hv hw
  obtain ⟨hv₁, hv₂, hν, hn, ha, hb⟩ := hv
  obtain ⟨h₁, h₂, _⟩ := clock_speeds hd ht hw.1 hw.2
  have hx : clockLeft dt k l ≠ 0 := left_ne_zero_of_mul (h₁ ▸ ha.ne')
  have hy : clockRight dt k l ≠ 0 := left_ne_zero_of_mul (h₂ ▸ hb.ne')
  exact ⟨sub_ne_zero.mpr hl, hν, hn, rfl, ⟨hs, ht⟩, ⟨hv₁, hw.1⟩, ⟨hv₂, hw.2⟩,
    ha.ne', hb.ne', hx, hy⟩

theorem probes_eq (hd : dt ≠ 0) (q : ℕ)
    (hs : 0 < omega 1 (waveNumber N m)) (ht : 0 < omega 1 (adjacent N m q))
    (hu : 0 < nextFrequency (waveNumber N m) (adjacent N m q)) :
    probes N m dt q = symbolData (waveNumber N m) (adjacent N m q) := by
  let k := waveNumber N m
  let l := adjacent N m q
  let r := multipleMode m q
  let M := N * (q + 1)
  have he : waveNumber M r = k := multiple_waveNumber N m q
  have hf : waveNumber M (r + 2) = 2 * l - k := third_waveNumber N m q
  have hν : 0 < tuned k l := div_pos ht hs
  have h₀ : probeFrequency M r dt 1 = omega 1 k := by
    rw [probeFrequency_eq r hd zero_lt_one (by rw [he]; exact hs.le), he]
  have h₁ : probeFrequency M (r + 1) dt 1 = omega 1 l :=
    probeFrequency_eq _ hd zero_lt_one ht.le
  have h₂ : probeFrequency M (r + 1) dt (tuned k l) = omega 1 k := by
    have hh : omega (tuned k l) (waveNumber M (r + 1)) = omega 1 k := tuned_match hs.ne' ht.ne'
    exact (probeFrequency_eq _ hd hν (by rw [hh]; exact hs.le)).trans hh
  have h₃ : probeFrequency M (r + 2) dt (tuned k l) = nextFrequency k l := by
    have hh : omega (tuned k l) (waveNumber M (r + 2)) = nextFrequency k l := by
      rw [hf, nextFrequency]
    exact (probeFrequency_eq _ hd hν (by rw [hh]; exact hu.le)).trans hh
  change (⟨waveNumber M (r + 1) - waveNumber M r,
    probeFrequency M (r + 1) dt 1 / probeFrequency M r dt 1,
    (probeFrequency M r dt 1, probeFrequency M (r + 1) dt 1),
    (probeFrequency M (r + 1) dt (probeFrequency M (r + 1) dt 1 / probeFrequency M r dt 1),
     probeFrequency M (r + 2) dt (probeFrequency M (r + 1) dt 1 / probeFrequency M r dt 1))⟩ :
    ProbeData) = symbolData k l
  rw [h₀, h₁, he, ← show tuned k l = omega 1 l / omega 1 k from rfl, h₂, h₃]
  rfl

/-- Granica pojedynczego ciągu na torusach o okresie N(q+1).
Współczynnik materiału dobieramy wyłącznie z prób próżniowych.
Wynik daje L7b i poprawkę czasu kroku z tych samych czterech pomiarów. -/
theorem three_mode_shapiro (hd : dt ≠ 0)
    (hs : 0 < omega 1 (waveNumber N m)) (hc : 0 < cos (waveNumber N m / 2))
    (ht : |dt * omega 1 (waveNumber N m) / 2| < 1) :
    let k := waveNumber N m
    let z := probes N m dt
    (∀ᶠ q in atTop, (z q).Valid dt) ∧
    Tendsto (fun q => (z q).index) atTop (𝓝 1) ∧
    Tendsto (fun q => (z q).delay id) atTop (𝓝 ((cos (k / 2) ^ 3)⁻¹)) ∧
    Tendsto (fun q => (z q).delay (readClock dt)) atTop
      (𝓝 (clockCos dt (omega 1 k) * (cos (k / 2) ^ 3)⁻¹)) := by
  intro k z
  have ha := adjacent_tendsto N m
  have he : ∀ᶠ q in atTop, z q = symbolData k (adjacent N m q) := by
    filter_upwards [ha.eventually (three_valid hs hc)] with q hq
    exact probes_eq hd q hs hq.1 hq.2.1
  refine ⟨?_, ((tuned_limit hs.ne').comp ha).congr' ?_,
    ((three_factor_limit hs hc).comp ha).congr' ?_, ((three_clock_limit hd hs hc ht).comp ha).congr' ?_⟩
  · filter_upwards [he, ha.eventually (symbolData_valid hd hs hc ht)] with q hq hv
    rwa [hq]
  · filter_upwards [he] with q hq
    rw [hq]
    rfl
  · filter_upwards [he] with q hq
    rw [hq]
    rfl
  · filter_upwards [he] with q hq
    rw [hq]
    rfl

theorem probe_limit_seed (hd : dt ≠ 0)
    (hs : 0 < omega 1 (waveNumber N m)) (hc : 0 < cos (waveNumber N m / 2))
    (ht : |dt * omega 1 (waveNumber N m) / 2| < 1) :
    Tendsto (fun q => (probes N m dt q).delay id) atTop
      (𝓝 (deriv (latticeGroupSlownessShapiro (waveNumber N m)) 1)) := by
  rw [(latticeGroupSlownessShapiro_hasDerivAt_one hc).deriv]
  exact (three_mode_shapiro hd hs hc ht).2.2.1

end SeedCore.V5.B5Shapiro

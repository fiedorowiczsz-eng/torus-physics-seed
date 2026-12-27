import SeedCore.V5.Optics.B5ShapiroEstimate
import SeedCore.V5.Optics.B5ShapiroFull

/-!
Pełna metryka SEED w warstwach wzdłuż osi. Nierówność drugiego rzędu
dla opóźnienia i mocy jest jednostajna względem chwili pomiaru, a także
ograniczonych niezerowych częstości fizycznych i kroków bezwymiarowych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_SUNConfinementAndOpticalMetric

/-- Wagi w pełnym polu, odczytane z tej samej rodziny co pierwsza wariacja. -/
def fullStack (γ GM b L : ℝ) (N : ℕ) : List (ℝ × ℝ) :=
  weights (radialStack γ GM b (radialNodes L N)) 1

def centeredFullDelay (γ GM b L dt Ω : ℝ) (j N : ℕ) : ℝ :=
  measuredSlope (N + j + j + 2) dt j j (fullStack γ GM b L N) (2 * L / N) Ω

def fullPower (γ GM b L dt Ω : ℝ) (j N : ℕ) : ℝ :=
  Complex.normSq (observedT (N + j + j + 2) dt j j (fullStack γ GM b L N)
    (calibrated dt (2 * L / N * Ω)))

def radialIndices (γ GM b L : ℝ) (N : ℕ) : List ℝ :=
  (radialNodes L N).map (fun x => opticalIndex γ (-GM / √(x ^ 2 + b ^ 2)))

theorem fullStack_eq (γ GM b L : ℝ) (N : ℕ) :
    fullStack γ GM b L N = isotropic (radialIndices γ GM b L N) := by
  rw [fullStack, full_weights, isotropic, radialIndices, List.map_map]
  rfl

theorem fullSample_eq (γ GM b L : ℝ) (N : ℕ) :
    fullSample γ GM b L N = 2 * L / N * lowDelay (isotropic (radialIndices γ GM b L N)) := by
  rw [← fullStack_eq, fullStack, lowDelay_radial, fullSample]

variable {γ GM b L : ℝ}

theorem radial_index_bound (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b) (x : ℝ) :
    let n := opticalIndex γ (-GM / √(x ^ 2 + b ^ 2))
    0 < n ∧ n ≤ opticalIndex γ (-GM / b) := by
  have hb' : 0 < b := by linarith
  have h₀ : 0 < 1 + 2 * (-GM / b) := by
    simpa [Real.sqrt_sq hb'.le] using (radial_regular hγ hm hb 0).1
  have hr : b ≤ √(x ^ 2 + b ^ 2) := by
    simpa only [Real.sqrt_sq hb'.le] using Real.sqrt_le_sqrt
      (show b ^ 2 ≤ x ^ 2 + b ^ 2 by nlinarith)
  have he : -GM / b ≤ -GM / √(x ^ 2 + b ^ 2) := by
    rw [div_le_div_iff₀ hb' (hb'.trans_le hr)]
    nlinarith [mul_le_mul_of_nonneg_left hr hm]
  obtain ⟨hd, _, hn⟩ := radial_regular hγ hm hb x
  refine ⟨hn, Real.sqrt_le_sqrt ?_⟩
  rw [div_le_div_iff₀ hd h₀]
  linarith [mul_nonneg (show 0 ≤ 1 + γ by linarith) (sub_nonneg.mpr he)]

set_option maxHeartbeats 900000 in
/-- Stała i próg zagęszczenia siatki są wspólne dla całego przedziału
częstości. Dozwolone są także ciągi z częstością zmierzającą do zera.
Ograniczenia na dt wynikają tu z pomiaru, bez tezy o stabilności
wszystkich modów torusa. -/
theorem full_delay_uniform (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (hL : 0 < L) (D : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ dt Ω : ℝ, dt ≠ 0 → |dt| ≤ D →
      Ω ≠ 0 → |Ω| ≤ P → ∀ j : ℕ,
      |centeredFullDelay γ GM b L dt Ω j N - shapiroFullIntegral γ GM b L| ≤ C / (N : ℝ) ^ 2 ∧
      |fullPower γ GM b L dt Ω j N - 1| ≤ C / (N : ℝ) ^ 2 := by
  let K := max 1 (opticalIndex γ (-GM / b))
  let B := 2 * L * |P|
  let I := shapiroFullIntegral γ GM b L
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨M, hM⟩ := uniform_cell K
  obtain ⟨S, _, hq⟩ := full_sample_error hγ hm hb hL
  let Q := columnError (2 * L) K M B
  let R := (D * B) ^ 2 / 8
  let C := max (Q + S + R * |I|) (powerError M B)
  have hc : 0 ≤ C := le_trans (sq_nonneg _) (le_max_right _ (powerError M B))
  refine ⟨C, hc, ?_⟩
  filter_upwards [mesh_eventually B D M] with N hmesh
  intro dt Ω hd ht ho hp j
  have hN := hmesh.positive
  have hlen : (radialIndices γ GM b L N).length = N := by
    simp [radialIndices, radialNodes_length L hN]
  have hw : ∀ n ∈ radialIndices γ GM b L N, 0 < n ∧ n ≤ K := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hu, hv⟩ := radial_index_bound hγ hm hb x
    exact ⟨hu, hv.trans (le_max_right _ _)⟩
  have hu : |2 * L * Ω| ≤ B := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * L)]
    unfold B
    rw [abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  obtain ⟨h₁, h₂⟩ := measured_estimate hK hM hmesh (by positivity : 0 < 2 * L)
    hd ht ho hu hw hlen j
  rw [← fullSample_eq] at h₁
  rw [centeredFullDelay, fullPower, fullStack_eq]
  have hv := hmesh.cosine ht (physical_scale hN hu)
  exact ⟨(combine_estimate h₁ hv (hq N hN)).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

/-- Wspólna granica dla dowolnych ograniczonych ciągów ostatecznie
niezerowych kroków i częstości fizycznych, bez ograniczenia liczby kroków. -/
theorem full_delay_bounded (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (hL : 0 < L) {D P : ℝ} (hP : 0 ≤ P) {dt Ω : ℕ → ℝ}
    (hd : ∀ᶠ N in atTop, dt N ≠ 0 ∧ |dt N| ≤ D)
    (ho : ∀ᶠ N in atTop, Ω N ≠ 0 ∧ |Ω N| ≤ P) (j : ℕ → ℕ) :
    Tendsto (fun N => centeredFullDelay γ GM b L (dt N) (Ω N) (j N) N) atTop
      (𝓝 (shapiroFullIntegral γ GM b L)) ∧
    Tendsto (fun N => fullPower γ GM b L (dt N) (Ω N) (j N) N) atTop (𝓝 1) := by
  obtain ⟨C, _, hc⟩ := full_delay_uniform hγ hm hb hL D hP
  constructor <;> apply quadratic_limit (C := C)
  · filter_upwards [hc, hd, ho] with N hh hu hv
    exact (hh (dt N) (Ω N) hu.1 hu.2 hv.1 hv.2 (j N)).1
  · filter_upwards [hc, hd, ho] with N hh hu hv
    exact (hh (dt N) (Ω N) hu.1 hu.2 hv.1 hv.2 (j N)).2

/-- Ustalona niezerowa częstość fizyczna. Nie linearyzujemy metryki
i nie bierzemy najpierw granicy długofalowej dla ustalonego N. -/
theorem full_delay_fixed (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (hL : 0 < L) {dt Ω : ℝ} (hd : dt ≠ 0) (ho : Ω ≠ 0) (j : ℕ → ℕ) :
    Tendsto (fun N => centeredFullDelay γ GM b L dt Ω (j N) N) atTop
      (𝓝 (shapiroFullIntegral γ GM b L)) ∧
    Tendsto (fun N => fullPower γ GM b L dt Ω (j N) N) atTop (𝓝 1) :=
  full_delay_bounded hγ hm hb hL (D := |dt|) (abs_nonneg Ω)
    (dt := fun _ => dt) (Ω := fun _ => Ω) (Eventually.of_forall fun _ => ⟨hd, le_rfl⟩)
    (Eventually.of_forall fun _ => ⟨ho, le_rfl⟩) j

end SeedCore.V5.B5Shapiro

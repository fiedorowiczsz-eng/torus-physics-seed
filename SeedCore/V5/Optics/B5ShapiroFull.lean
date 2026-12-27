import SeedCore.V5.Optics.B5ShapiroFullIntegral
import SeedCore.V5.Optics.B5ShapiroLowObserved

/-!
Pełna całka osiowa SEED dla skończonej siły pola. Kolejność granic jest
istotna. Najpierw wysyłamy częstość fizyczną do zera przy stałej liczbie
warstw. Potem zagęszczamy siatkę. Nie zamieniamy tych granic.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro

open Real Filter Topology
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_DiscreteOpticalInvariants

theorem full_weights (γ GM b : ℝ) (xs : List ℝ) :
    weights (radialStack γ GM b xs) 1 =
      xs.map (fun x =>
        let a := opticalIndex γ (-GM / √(x ^ 2 + b ^ 2))
        (a, a)) := by
  simp [weights, radialStack, Function.comp_def, metricLayer, metricIndex]

theorem lowDelay_radial (γ GM b : ℝ) (xs : List ℝ) :
    lowDelay (weights (radialStack γ GM b xs) 1) =
      (xs.map (shapiroFullIntegrand γ GM b)).sum := by
  rw [full_weights]
  induction xs with
  | nil => simp [lowDelay, lowLength]
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, lowDelay_cons, List.sum_cons, ih]
    dsimp only [shapiroFullIntegrand]
    ring

/-- Skończona siła pola t = 1. W tym pomiarze różniczkujemy fazę
po częstości, bez różniczkowania względem zaburzenia wag. -/
def fullDelay (γ GM b L dt : ℝ) (j N : ℕ) (Ω : ℝ) : ℝ :=
  let layers := radialStack γ GM b (radialNodes L N)
  let h := 2 * L / N
  h * observedYeeDelay (N + j + j + 2) dt j j layers (h * Ω) 1

theorem fullDelay_as_derivative (γ GM b L dt Ω : ℝ) (j N : ℕ) :
    let layers := radialStack γ GM b (radialNodes L N)
    let h := 2 * L / N
    fullDelay γ GM b L dt j N Ω =
      deriv (fun u => observedPhase (N + j + j + 2) dt j j layers
        (calibrated dt (h * u)) 1) Ω := by
  intro layers h
  exact (observed_clock_rescale (N := N + j + j + 2) (dt := dt)
    (r := j) (j := j) (L := layers) h Ω 1).symm

variable {γ GM b L dt : ℝ}

theorem finite_stack_long_wave (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (hL : 0 < L) (hd : dt ≠ 0) (j : ℕ) {N : ℕ} (hN : 0 < N) :
    Tendsto (fullDelay γ GM b L dt j N) (𝓝[≠] (0 : ℝ)) (𝓝 (fullSample γ GM b L N)) := by
  let layers := radialStack γ GM b (radialNodes L N)
  have he : layers.length = N := by simp [layers, radialStack, radialNodes_length L hN]
  have hw : ∀ z ∈ weights layers 1, 0 < z.1 ∧ 0 < z.2 := by
    unfold layers
    rw [full_weights]
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    have hp := (radial_regular hγ hm hb x).2.2
    exact ⟨hp, hp⟩
  have ht := observed_yee_long_wave (N := N + j + j + 2) (j := j) (r := j)
    hd hw (by omega) (by omega)
  let h := 2 * L / N
  have hh : HasDerivAt (fun Ω : ℝ => h * Ω) h 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul h
  have hu := hh.tendsto_nhdsNE (by unfold h; positivity)
  simp only [mul_zero] at hu
  have hr := (ht.comp hu).const_mul h
  unfold layers at hr
  rw [lowDelay_radial] at hr
  exact hr

/-- Granica iterowana dla pełnego wskaźnika. Wystarcza regularność
`2 GM < b`, stałe `dt ≠ 0` i dowolny wybór liczby kroków j(N). -/
theorem full_delay_iterated_limit (hγ : -1 ≤ γ) (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (hL : 0 < L) (hd : dt ≠ 0) (j : ℕ → ℕ) :
    (∀ N : ℕ, 0 < N →
      Tendsto (fullDelay γ GM b L dt (j N) N) (𝓝[≠] (0 : ℝ)) (𝓝 (fullSample γ GM b L N))) ∧
    Tendsto (fullSample γ GM b L) atTop (𝓝 (shapiroFullIntegral γ GM b L)) :=
  ⟨fun N hN => finite_stack_long_wave hγ hm hb hL hd (j N) hN,
    full_sample_limit hγ hm hb hL⟩

/-- W przypadku Nordströma sam profil wag jest próżniowy na całej
liście, już przy skończonych parametrach fizycznych. -/
theorem nordstrom_weights (hm : 0 ≤ GM) (hb : 2 * GM < b) (xs : List ℝ) :
    weights (radialStack (-1) GM b xs) 1 = weights (radialStack (-1) GM b xs) 0 := by
  simp only [weights, radialStack, List.map_map]
  apply List.map_congr_left
  intro x _
  dsimp only [Function.comp_apply, metricLayer]
  rw [metricIndex_zero, metricIndex, one_mul, opticalIndex_nordstrom_eq_one
    (radial_regular (γ := -1) le_rfl hm hb x).1]

/-- Brak nadwyżki czasu dla γ = −1 jest dokładny już na każdej
skończonej kracie, przed przejściem do obu granic. -/
theorem nordstrom_full_zero (hm : 0 ≤ GM) (hb : 2 * GM < b)
    (L dt Ω : ℝ) (j N : ℕ) : fullDelay (-1) GM b L dt j N Ω = 0 := by
  let W := radialStack (-1) GM b (radialNodes L N)
  have he : weights W 1 = weights W 0 := nordstrom_weights hm hb _
  have hz (w : ℝ) : observedPhase (N + j + j + 2) dt j j W w 1 = 0 := by
    rw [observedPhase, he]
    by_cases h : observedT (N + j + j + 2) dt j j (weights W 0) w = 0
    · simp [h]
    · rw [div_self h, Complex.arg_one]
  rw [fullDelay_as_derivative]
  unfold W at hz
  simp_rw [hz]
  simp

end SeedCore.V5.B5Shapiro

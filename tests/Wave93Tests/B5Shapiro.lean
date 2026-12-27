import SeedCore.V5.Optics.B5ShapiroComparison
import SeedCore.V5.Optics.B5ShapiroConsistency
import SeedCore.V5.Optics.B5ShapiroCut
import SeedCore.V5.Optics.B5ShapiroInterface
import SeedCore.V5.Optics.B5ShapiroMetric
import SeedCore.V5.Optics.B5ShapiroPolynomial
import SeedCore.V5.Optics.B5ShapiroReadout
import SeedCore.V5.Optics.B5ShapiroRecognition
import SeedCore.V5.Optics.B5ShapiroRing

/-! Niezależne przypadki kontrolne z konkretnymi danymi. -/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B5Shapiro.Tests

open Real Filter Topology
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants

abbrev sixGrid : Fin 3 → ℕ := fun _ => 6

theorem omega_pi_third : omega 1 (π / 3) = 1 := by
  rw [omega, show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]
  norm_num

/-- W próżni przy `dt = 1/2` i `k = π/3` cosinus fazy kroku wynosi
`7/8`. Po trzech krokach odczytujemy dokładnie `7/128`. -/
theorem three_steps :
    ((opticalYeeStep (1 / 2) (fun _ _ => 1) (fun _ _ _ => 1))^[3]
      (plane (n := sixGrid) 0 1 (1 / 2) 1 (waveK0 sixGrid 1) 0)).1 1 0 = 7 / 128 := by
  have hk : waveK0 sixGrid 1 = π / 3 := by
    norm_num [waveK0, sixGrid]
    ring
  have hw : waveOmega0 sixGrid 1 = 1 := by
    rw [waveOmega0, hk, show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]
    norm_num
  have ht : |(1 / 2 : ℝ) * (waveOmega0 sixGrid 1 / 1) / 2| < 1 := by rw [hw]; norm_num
  have hc : cos (angle (1 / 2) 1) = 7 / 8 := by
    have hh := cos_two_mul (angle (1 / 2) 1 / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cos_sq',
      angle_dispersion (by norm_num)] at hh
    norm_num at hh
    exact hh
  rw [seed_plane_iter 1 ht]
  simp only [plane, liftState, liftField, ite_true, Pi.zero_apply, Fin.val_zero, Nat.cast_zero,
    mul_zero, sub_zero, zero_add, hw, div_one, Nat.cast_ofNat, cos_three_mul, hc]
  norm_num

theorem refracted_quarter : refracted (π / 3) (√2) = π / 2 := by
  rw [refracted, omega_pi_third]
  symm
  apply angle_unique
  · rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  · rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four, one_mul]

/-- Ta sama częstość ma rzeczywistą liczbę falową w materiale, lecz
sześć węzłów nie mieści całkowitej liczby okresów. -/
theorem passband_without_mode :
    (∃ k, omega (√2) k = omega 1 (π / 3)) ∧
    ¬ ∃ m : ℤ, |waveK0 sixGrid m| ≤ π ∧ omega (√2) (waveK0 sixGrid m) = omega 1 (π / 3) := by
  have hn : √(2 : ℝ) ≠ 0 := by positivity
  constructor
  · refine ⟨π / 2, ?_⟩
    rw [omega, show π / 2 / 2 = π / 4 by ring, sin_pi_div_four, omega_pi_third]
    field_simp
  · rw [matched_mode_iff hn]
    rintro ⟨_, hp⟩
    have hh := hp 0
    rw [refracted_quarter, zero_add, show π / 2 * (sixGrid 0 : ℝ) = 2 * π + π by
      norm_num [sixGrid]; ring, cos_add_pi, cos_two_pi, cos_zero] at hh
    norm_num at hh

theorem jump_value :
    (opticalYeeStep (1 / 2) (layerE (n := fourGrid) 0 jump) (layerP 0 jump)
      (planeCosMode 1, 0)).2 1 (fun _ => 1) = -1 / 8 := by
  rw [(jump_kick (1 / 2)).2]
  norm_num

/-- Dwie nierówne warstwy. Wartość śladu jest obliczona z ich komórek. -/
theorem two_cell_trace :
    transferTrace (3 / 2) [(1, 1), (2, 2)] = 2 ∧
    transferTrace 1 [(1, 1), (2, 2)] ≠ 2 := by
  norm_num [transferTrace, march, cell]

/-- W obu ośrodkach fala jest propagująca. Mimo to pojedyncza komórka
`ν = 3/2` odbija `3/19` mocy. -/
theorem reflected_fraction :
    |(3 / 2 : ℝ) * 1 / 2| < 1 ∧
    Complex.normSq (reflection 1 [(3 / 2, 3 / 2)]) = 3 / 19 := by
  have hw : OpenBand 1 := ⟨by norm_num, by norm_num⟩
  have h := scattering_power hw [(3 / 2, 3 / 2)]
  rw [single_transmitted_power hw, mul_pow, clockCos_eq, Real.sq_sqrt (by norm_num)] at h
  norm_num at h
  constructor
  · norm_num
  · linarith

theorem metric_pair :
    HasDerivAt (excessDelay ([(-1 / 4 : ℝ), -1 / 4].map (metricLayer 1)) 1)
      ((√(3 / 4 : ℝ)) ^ 3)⁻¹ 0 := by
  have h := stack_delay_derivative (w := 1) ⟨by norm_num, by norm_num⟩
    ([(-1 / 4 : ℝ), -1 / 4].map (metricLayer 1))
  rw [metric_contrast, clockCos_eq] at h
  norm_num at h ⊢
  exact h

theorem raw_delay_smaller :
    deriv (yeeGroupSlow (1 / 2) (π / 3)) 1 < deriv (groupSlow (π / 3)) 1 := by
  apply yee_shapiro_strict (by norm_num)
  · rw [show π / 3 / 2 = π / 6 by ring, cos_pi_div_six]
    positivity
  · rw [show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]
    norm_num
  · rw [omega_pi_third]
    norm_num

/-- W paśmie pojedynczego modu, dla kroku większego od jednego,
nierówność L7a i L7b w czasie numerycznym odwraca kierunek. -/
theorem reversed_order :
    deriv (yeeGroupSlow (3 / 2) (π / 3)) 1 < deriv (yeeHomSlow (3 / 2) (π / 3)) 1 := by
  have hc : 0 < cos (π / 3 / 2) := by
    rw [show π / 3 / 2 = π / 6 by ring, cos_pi_div_six]
    positivity
  have ht : |3 / 2 * omega 1 (π / 3) / 2| < 1 := by rw [omega_pi_third]; norm_num
  have hp := clockCos_pos ht
  have hs : sin (π / 3 / 2) = 1 / 2 := by rw [show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]
  rw [← sub_neg, matched_minus_fixed (by norm_num) hc ht]
  apply div_neg_of_neg_of_pos _ (by positivity)
  rw [hs]
  norm_num

def alternating : Row 2 := fun i => if i = 0 then 1 else 2

/-- Niejednorodny torus o okresie dwa zachowuje falę Nyquista dla
dowolnej fazy początkowej przy `ν=2`. -/
theorem alternating_pass (φ : ℝ) (j : ℕ) :
    let ne := layerE (n := box 2) 0 (fun _ => 3)
    let np := layerP (n := box 2) 0 alternating
    alternating 0 ≠ alternating 1 ∧
    (opticalYeeStep 1 ne np)^[j] (plane 0 1 1 2 π φ) =
      plane 0 1 1 2 π (φ + j * angle 1 (omega 2 π)) := by
  have hm : waveNumber 2 1 = π := by norm_num [waveNumber]
  have hw : omega 2 π = 1 := by rw [omega, sin_pi_div_two]; norm_num
  have hs := stratified_layers (n := box 2) (d := 0) (b := 1) (by decide)
    (fun _ => 3) alternating
  refine ⟨by norm_num [alternating], nyquist_plane_iter (by decide) hs hm ?_ ?_ φ j⟩
  · intro i
    change (3 : ℝ)⁻¹ * ((alternating i)⁻¹ + (alternating (i - 1))⁻¹) * 2 = omega 2 π ^ 2
    rw [hw]
    fin_cases i <;> norm_num [alternating, show (0 : Fin 2) - 1 = 1 by decide]
  · rw [hw]
    norm_num

/-- Częstość poza pasmem rzeczywistej fazy. Trzy kroki dają nadal
jednoznaczne amplitudy rzeczywiste. -/
theorem outside_three :
    (¬ ∃ θ : ℝ, sin (θ / 2) = 1 * 3 / 2) ∧
    amplitudesAt 3 1 (1, 0) 3 = (-161, 144) := by
  refine ⟨no_real_angle (by norm_num), ?_⟩
  rw [amplitudesAt_succ, amplitudesAt_succ, amplitudesAt_succ, amplitudesAt_zero]
  norm_num [amplitudeStep]

/-- Rekonstrukcja z pól 3D w punktach 3 i 4 po dwóch krokach na
torusie o okresie 8. Moc transmitowana dopełnia odbite `3/19`. -/
theorem two_sensors :
    Complex.normSq (observedT 8 (1 / 2) 2 2 [(3 / 2, 3 / 2)] 1) = 16 / 19 := by
  have hw : OpenBand 1 := ⟨by norm_num, by norm_num⟩
  have hL : ∀ z ∈ [((3 / 2 : ℝ), (3 / 2 : ℝ))], 0 < z.1 ∧ 0 < z.2 := by norm_num
  rw [observedT, measuredScatter_eq (N := 8) (dt := 1 / 2) hw (by norm_num) hL 2 2
    (by decide) (by decide)]
  change Complex.normSq (transmission 1 [(3 / 2, 3 / 2)]) = 16 / 19
  linarith [scattering_power hw [(3 / 2, 3 / 2)], reflected_fraction.2]

/-- Oba zegary dla dwóch pełnych wag optycznych. Odczyt po dwóch
krokach z punktów 4 i 5 na tym samym torusie o okresie 8. -/
theorem observed_metric_pair :
    let L := [(-1 / 4 : ℝ), -1 / 4].map (metricLayer 1)
    HasDerivAt (observedDelay 8 (1 / 2) 2 2 L 1) (((√3 / 2) ^ 3)⁻¹) 0 ∧
    HasDerivAt (observedYeeDelay 8 (1 / 2) 2 2 L (yeeOmega (1 / 2) 1 (π / 3)))
      (√(15 / 16 : ℝ) * ((√3 / 2) ^ 3)⁻¹) 0 := by
  intro L
  have hc : cos (π / 3 / 2) = √3 / 2 := by rw [show π / 3 / 2 = π / 6 by ring, cos_pi_div_six]
  have hs : sin (π / 3 / 2) ≠ 0 := by rw [show π / 3 / 2 = π / 6 by ring, sin_pi_div_six]; norm_num
  have hh := (observed_shapiro (N := 8) (dt := 1 / 2) (k := π / 3) (r := 2) (j := 2) (L := L)
    (by norm_num) (by rw [hc]; positivity) hs (by rw [omega_pi_third]; norm_num)
    (by simp [L]) (by simp [L])).2
  have hL : contrast L = 1 := by unfold L; rw [metric_contrast]; norm_num
  rw [hL, hc, omega_pi_third, clockCos_eq] at hh
  norm_num at hh ⊢
  exact hh

/-- Przykład ze skończonym kontrastem w granicy długofalowej.
Jedna warstwa próbkuje punkt x = −3, r = 5 i Φ = −1/5. -/
theorem full_single_cell :
    Tendsto (fullDelay 1 1 4 3 (1 / 2) 2 1) (𝓝[≠] (0 : ℝ))
      (𝓝 (6 * (√(7 / 3 : ℝ) - 1))) := by
  have h := finite_stack_long_wave (γ := 1) (GM := 1) (b := 4) (L := 3)
    (dt := 1 / 2) (N := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    2 (by decide)
  have he : fullSample 1 1 4 3 1 = 6 * (√(7 / 3 : ℝ) - 1) := by
    simp [fullSample, radialNodes]
    rw [SeedCore.L5_OpticalStabilityAndRemainder.shapiroFullIntegrand,
      SeedCore.L5_SUNConfinementAndOpticalMetric.opticalIndex,
      show (-3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rwa [he] at h

/-- Cztery wartości po jednym kroku. W próżni są to mody 2 i 3
na okresie 12, w materiale 3 i 4. Współczynnik √2 pochodzi z odczytów. -/
theorem four_probes :
    probes 6 1 (1 / 2) 1 = ⟨π / 6, √2, (1, √2), (1, √3 / √2)⟩ := by
  have hk : waveNumber 6 1 = π / 3 := by norm_num [waveNumber]; ring
  have hl : adjacent 6 1 1 = π / 2 := by norm_num [adjacent, waveNumber, multipleMode]; ring
  have hu : omega 1 (π / 2) = √2 := by
    rw [omega, show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]
    ring
  have hv : tuned (π / 3) (π / 2) = √2 := by rw [tuned, hu, omega_pi_third, div_one]
  have hw : nextFrequency (π / 3) (π / 2) = √3 / √2 := by
    rw [nextFrequency, hv, omega, show (2 * (π / 2) - π / 3) / 2 = π / 3 by ring,
      sin_pi_div_three]
    ring
  rw [probes_eq (N := 6) (m := 1) (dt := 1 / 2) (by norm_num) 1 (by rw [hk, omega_pi_third]; norm_num)
    (by rw [hl, hu]; positivity) (by rw [hk, hl, hw]; positivity), hk, hl, symbolData,
    hv, hu, omega_pi_third, hw, show π / 2 - π / 3 = π / 6 by ring]

/-- Ta sama nośna π/3, teraz na rosnących torusach.
Pochodna SEED jest granicą ilorazów czterech rzeczywistych odczytów. -/
theorem four_probes_limit :
    Tendsto (fun q => (probes 6 1 (1 / 2) q).delay id) atTop (𝓝 (((√3 / 2) ^ 3)⁻¹)) := by
  have hk : waveNumber 6 1 = π / 3 := by norm_num [waveNumber]; ring
  have hc : cos (waveNumber 6 1 / 2) = √3 / 2 := by
    rw [hk, show π / 3 / 2 = π / 6 by ring, cos_pi_div_six]
  have h := (three_mode_shapiro (N := 6) (m := 1) (dt := 1 / 2) (by norm_num)
    (by rw [hk, omega_pi_third]; norm_num) (by rw [hc]; positivity)
    (by rw [hk, omega_pi_third]; norm_num)).2.2.1
  rwa [hc] at h

theorem branch_discrepancy :
    deriv (fun w => Complex.arg (cutRatio w)) 1 < deriv (centeredPhase cutRatio 1) 1 := by
  obtain ⟨_, hp, hd, _, hz⟩ := cut_readout
  rwa [hd.deriv, hz]

/-- Dla odcinka [−3,3] z b = 4 pierwsza wariacja jest 4 log 2. -/
theorem measured_log :
    Tendsto (fun N => physicalDelay 1 1 4 3 (1 / 2) 1 N N) atTop (𝓝 (4 * log 2)) := by
  have h := physical_delay_limit (dt := 1 / 2) (Ω := 1) (by norm_num) one_ne_zero 1 1
    (b := 4) (L := 3) (by norm_num) (by norm_num) (fun N => N)
  rw [SeedCore.L5_WeakFieldOpticsIntegrals.shapiroIntegral_exact 1 1 (b := 4) (by norm_num),
    show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  norm_num at h
  exact h

/-- Skończony kontrast i stała niezerowa częstość fizyczna.
Czas i moc po N krokach pochodzą z tego samego pomiaru. -/
theorem fixed_full_example :
    Tendsto (fun N => centeredFullDelay 1 1 4 3 (1 / 2) 1 N N) atTop
      (𝓝 (SeedCore.L5_OpticalStabilityAndRemainder.shapiroFullIntegral 1 1 4 3)) ∧
    Tendsto (fun N => fullPower 1 1 4 3 (1 / 2) 1 N N) atTop (𝓝 1) :=
  full_delay_fixed (γ := 1) (GM := 1) (b := 4) (L := 3) (dt := 1 / 2) (Ω := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero (fun N => N)

/-- W tym samym przykładzie pełna odpowiedź jest na dostatecznie
drobnych siatkach ściśle większa od liniowej. -/
theorem full_example_order :
    ∀ᶠ N in atTop, 0 < physicalDelay 1 1 4 3 (1 / 2) 1 N N ∧
      physicalDelay 1 1 4 3 (1 / 2) 1 N N < centeredFullDelay 1 1 4 3 (1 / 2) 1 N N :=
  observed_full_gt_linear (γ := 1) (GM := 1) (b := 4) (L := 3) (dt := 1 / 2) (Ω := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero (fun N => N)

theorem nordstrom_example (j N : ℕ) :
    centeredFullDelay (-1) 1 4 3 (1 / 2) 1 j N = 0 ∧ fullDelay (-1) 1 4 3 (1 / 2) j N 1 = 0 :=
  ⟨nordstrom_centered_zero (by norm_num) (by norm_num) _ _ _ _ _,
    nordstrom_full_zero (by norm_num) (by norm_num) _ _ _ _ _⟩

end SeedCore.V5.B5Shapiro.Tests

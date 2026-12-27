import SeedCore.V5.Green.B8GreenAlias

/-! # B8.1. Sprawdzenia znaku, skali, degeneracji osi oraz aliasingu -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.B8Green

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_CoulombAndGreen
open SeedCore.L5_TransverseMaxwellAndOpticsImpact.Maxwell
open SeedCore.L0_Seed
open MeasureTheory UnitAddTorus

namespace Tests

/-- Niezależne od analizy Fouriera odwrócenie laplasjanu z usunięciem
stałej na dowolnym prostokątnym torusie. -/
theorem inverse_of_lap {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (f : ScalarField n) :
    lapGreen (lap f) = centre f := by
  symm
  apply lapGreen_unique (centre_neutral f)
  funext x
  unfold lap divergence diff electro centre
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Torus o wymiarach 2 × 1 × 1. -/
abbrev strip (a : Fin 3) := (if a = 0 then 1 else 0) + 1
def stripe (x : Sites strip) : ℝ := if x 0 = 0 then 1 else -1

/-- Na osi długości dwa obaj sąsiedzi są tym samym węzłem, ale mają
osobne wkłady. Pozostałe osie są jednopunktowe. -/
theorem strip_lap (x : Sites strip) : lap stripe x = 4 * stripe x := by
  have ha (j : Fin 2) : (if j + 1 = 0 then (1 : ℝ) else -1) = -(if j = 0 then 1 else -1) := by
    fin_cases j <;> norm_num
  have hb (j : Fin 2) : (if j - 1 = 0 then (1 : ℝ) else -1) = -(if j = 0 then 1 else -1) := by
    fin_cases j <;> norm_num
  simp only [lap, divergence, diff, electro, after_before, Fin.sum_univ_three]
  have h₀ : stripe (after 0 x) = -stripe x := by
    rw [stripe, after, Function.update_self]
    exact ha (x 0)
  have h₁ : stripe (before 0 x) = -stripe x := by
    rw [stripe, before, Function.update_self]
    exact hb (x 0)
  have he (a : Fin 3) (h : a ≠ 0) : stripe (after a x) = stripe x ∧ stripe (before a x) = stripe x := by
    simp [stripe, after, before, Ne.symm h]
  rw [h₀, h₁, (he 1 (by decide)).1, (he 1 (by decide)).2, (he 2 (by decide)).1,
    (he 2 (by decide)).2]
  ring

theorem strip_inverse : lapGreen stripe 0 = 1 / 4 := by
  have hs : ∑ x, stripe x = 0 := by
    have h := lap_sum_zero stripe
    simp only [strip_lap, ← Finset.mul_sum] at h
    linarith
  have he : lap (fun x => stripe x / 4) = stripe := by
    funext x
    have hl : lap (fun y => stripe y / 4) x = lap stripe x / 4 := by
      unfold lap divergence diff electro
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hl, strip_lap]
    ring
  have hz : (∑ x, stripe x / 4) = 0 := by rw [← Finset.sum_div, hs, zero_div]
  rw [← lapGreen_unique hz he]
  simp [stripe]

/-- Bezpośrednie sprawdzenie objętości i usuwania składowej stałej
na dwuwęzłowym pasku. -/
theorem strip_kernel : kernel (0 : Sites strip) = (1 / 8 : ℂ) := by
  have hc : Fintype.card (Sites strip) = 2 := by
    simp [Sites, strip, Fintype.card_pi, Fin.prod_univ_three]
  have hzero (x : Sites strip) : x = 0 ↔ x 0 = 0 := by
    refine ⟨fun h => congrFun h 0, fun h => ?_⟩
    funext a
    fin_cases a
    · exact h
    · exact Subsingleton.elim (α := Fin 1) _ _
    · exact Subsingleton.elim (α := Fin 1) _ _
  have he : centre (point (0 : Sites strip)) = fun x => stripe x / 2 := by
    funext x
    rw [centre, point_mass, hc]
    simp only [point, hzero, stripe]
    split <;> norm_num
  have hl : lap (fun x => stripe x / 8) = centre (point (0 : Sites strip)) := by
    rw [he]
    funext x
    have hu : lap (fun y => stripe y / 8) x = lap stripe x / 8 := by
      unfold lap divergence diff electro
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hu, strip_lap]
    ring
  have hz : (∑ x, stripe x / 8) = 0 := by
    have h := centre_neutral (point (0 : Sites strip))
    rw [he] at h
    simp only [← Finset.sum_div] at h ⊢
    linarith
  rw [kernel_real, ← lapGreen_unique hz hl]
  norm_num [stripe]

/-- Brak niezerowych modów na siatce jednopunktowej. -/
theorem single_site_kernel : kernel (0 : Grid 0) = 0 := by
  have he : Finset.univ.erase (0 : Mode (cube (0 + 1))) = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_modes, card_cube]
    decide
  rw [kernel, he, Finset.sum_empty, mul_zero]

/-- Częstotliwość ujemna z amplitudą urojoną rozróżnia znaki wykładnika. -/
theorem negative_wave :
    tone ![-1, 0, 0] Complex.I ![1 / 4, 0, 0] = 1 := by
  have he : (∑ a, momentum ![-1, 0, 0] a * (![1 / 4, 0, 0] : Coord) a) =
      -(Real.pi / 2) := by
    simp [momentum, Fin.sum_univ_three]
    ring
  rw [tone, phase, he]
  simp [rot]

/-- Dolny koniec zakresu współczynnika asymptotycznego jest osiągalny. -/
theorem body_diagonal_bias : bias ![1, 1, 1] = 1 / 36 := by
  have hp := Real.pi_pos
  simp [bias, quartic, eigen, radiusSq, momentum, Fin.sum_univ_three]
  field_simp
  ring

/-- W skali fizycznej przy boku z dwoma węzłami mamy h²/4 = 1/16. -/
theorem coarse_scale :
    scaledGreen (spacing 1) (sample 1 (monoIndex 1) amp) 0 = 1 / 16 := by
  have he : symbolSq (residue 1 (axial 1)) = 4 := cube_two.2.1
  rw [axial_scaled le_rfl, gridEigen, scaledSymbol, he]
  norm_num [spacing]

def mixed : Fin 2 → Wave := ![axial 3, axial 1]

/-- Okres trzy. Pierwszy mod wejściowy aliasuje do zera, drugi pozostaje.
Odrzucenie wszystkich danych i odjęcie średniej mają różne skutki. -/
theorem mixed_alias :
    mean (source mixed (fun _ => 1)) = 0 ∧
    lapGreen (sample 2 mixed (fun _ => 1)) = 0 ∧
    lapGreen (centre (sample 2 mixed (fun _ => 1))) ≠ 0 := by
  have h₁ := axial_ne (by decide : 0 < 1)
  have h₃ := axial_ne (by decide : 0 < 3)
  have hd : residue 2 (axial 3) = 0 := alias_dc 2
  have hl : residue 2 (axial 1) ≠ 0 := resolved_nonzero (axial_resolved (by decide : 1 ≤ 2)) h₁
  have hm : aliasMean 2 mixed (fun _ => 1) = 1 := by
    simp [aliasMean, mixed, Fin.sum_univ_two, hd, hl]
  refine ⟨?_, green_off_domain _ ?_, ?_⟩
  · rw [source_mean]
    simp [zeroPart, mixed, Fin.sum_univ_two, h₁, h₃]
  · rw [Ne, sample_neutral_iff, hm]
    exact one_ne_zero
  · intro h
    have he := congrFun (lap_lapGreen (centre_neutral (sample 2 mixed (fun _ => 1)))) 0
    rw [h, centre_sample, hm, sample, node_zero] at he
    norm_num [lap, divergence, diff, electro, source, packet, Fin.sum_univ_two, tone_origin] at he

/-- W kontinuum źródło stałe również łamie warunek zgodności. -/
theorem incompatible_periodic_source :
    ¬ ∃ u : Coord → ℝ, ContDiff ℝ 2 u ∧ UnitPeriodic u ∧ minusDelta u = (fun _ => 1) := by
  rintro ⟨u, hu, hp, he⟩
  have hm := mean_minusDelta hu hp
  rw [he, mean_constant] at hm
  exact one_ne_zero hm

/-- Na brzegu pasma Nyquista część sinusowa może być niewidoczna
na jednej siatce, mimo dodatniej normy funkcji ciągłej. -/
theorem edge_sine_invisible (j : ℕ) :
    sample (2 * j + 1) (monoIndex (j + 1)) (fun _ => Complex.I) = 0 ∧
    torusL2 (source (monoIndex (j + 1)) (fun _ => Complex.I)) = Real.sqrt (1 / 2) := by
  constructor
  · funext x
    simp only [sample, source, packet, Fintype.sum_unique, monoIndex, one_mul, tone]
    rw [← edge_real j x]
    simp
  · have h : axial (j + 1) + axial (j + 1) ≠ 0 := by
      intro he
      have hz : ((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = 0 := congrFun he 0
      omega
    have hm := tone_product_mean (axial (j + 1)) (axial (j + 1)) Complex.I Complex.I
    simp only [ite_eq_right h, sub_self, ite_true, Complex.star_def, Complex.conj_I,
      mul_neg, Complex.I_mul_I, neg_neg, Complex.one_re, zero_add] at hm
    simp only [torusL2, source, packet, Fintype.sum_unique, one_mul, monoIndex, sq]
    exact congrArg Real.sqrt (by linarith)

/-- Dla pierwszego kosinusa profil osiąga wartość skrajną w początku. -/
theorem first_peak : peak (correction (monoIndex 1) amp) = 1 / 12 := by
  obtain ⟨⟨y, hy⟩, hb⟩ := packet_peak (monoIndex 1) amp bias
  have hh := hb 0
  have hv (z : Coord) : packet (monoIndex 1) amp bias z = 1 / 12 * tone (axial 1) 1 z := by
    simp [packet, monoIndex, amp, axial_bias (by decide : 0 < 1)]
  rw [hv] at hy
  rw [hv, tone_origin, Complex.one_re, mul_one] at hh
  refine le_antisymm (hy.symm.trans_le ?_) ?_
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)]
    exact mul_le_of_le_one_right (by norm_num) (by simpa using tone_bound (axial 1) 1 y)
  · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)] at hh
    exact hh

/-- W okresie dwa częstotliwości ±1 mają to samo próbkowanie.
Współczynnik 1/16 rozdziela się równo między oba charaktery torusa. -/
theorem two_edge_coeff : mFourierCoeff (densityLp 1) (axial 1) = (1 / 32 : ℂ) := by
  have hp : listed 1 (axial 1) := edge_balanced 0
  have hm : ¬ listed 1 (-(axial 1)) := by
    intro h
    have he := congrFun (show balanced 1 (residue 1 (-(axial 1))) = -(axial 1) from h) 0
    change (((-1 : ℤ) : ZMod 2)).valMinAbs = (-1 : ℤ) at he
    have hh := ((ZMod.valMinAbs_spec _ _).mp he).2.1
    norm_num at hh
  have hs : symbolSq (residue 1 (axial 1)) = 4 := cube_two.2.1
  rw [← mFourierBasis_repr, densityLp_repr, densityCoeff, latticeCoeff, latticeCoeff,
    ite_eq_left hp, ite_eq_right hm, gridEigen, scaledSymbol, hs]
  norm_num [spacing]

/-- Sprawdzenie znormalizowanej wartości ciągłego splotu dla kosinusa. -/
theorem first_convolution :
    (∫ t, (periodicGreen t).re * torusSource (monoIndex 1) amp (project 0 - t) ∂torusMeasure) =
      1 / (4 * Real.pi ^ 2) := by
  rw [periodicGreen_convolution, axial_inverse, Nat.cast_one, mul_one, mul_pow, one_div]
  norm_num

/-- Na jednopunktowym torusie interpolant L5 znika wszędzie.
Jądro graniczne ma dodatnią normę. -/
theorem one_site_L2 : densityLp 0 = 0 ∧ 0 < ‖periodicGreen‖ := by
  have hz : (densityKernel (spacing 0) : ScalarField (cube (0 + 1))) = 0 := by
    funext x
    have hx : x = 0 := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    rw [densityKernel, hx, single_site_kernel]
    simp
  have hc : densityContinuous 0 = 0 := by
    ext1 t
    obtain ⟨y, rfl⟩ := project_open.surjective t
    rw [densityContinuous_project, hz]
    simp [extension, source, packet, balancedAmp, coefficient, tone]
  have he : densityLp 0 = 0 := by rw [densityLp, hc, map_zero]
  have hl := (density_L2_sharp 0).1
  rw [he, zero_sub, norm_neg] at hl
  exact ⟨he, lt_of_lt_of_le (div_pos (Real.sqrt_pos_of_pos (spacing_pos 0)) (by positivity)) hl⟩

/-- W okresie dwa z szeregu geometrycznego aliasuje dokładnie 1/3. -/
theorem dyadic_charge_two : sampledMean 1 = 1 / 3 := by
  rw [sampledMean_exact]
  norm_num

end Tests

end SeedCore.V5.B8Green

end

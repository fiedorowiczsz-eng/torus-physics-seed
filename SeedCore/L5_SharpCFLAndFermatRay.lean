import SeedCore.L5_OpticalStabilityAndRemainder

/-!
# SeedCore.L5_SharpCFLAndFermatRay — Ostrość progu CFL (`12 / (ne_min · np_min)`), całki niewłaściwe reszt na `ℝ` oraz nieliniowa zasada Fermata (prawo Bouguera, prędkość jednostkowa i dokładna krzywizna promienia)

Fala 21 — zamyka wprost punkty §5.6(a), §5.6(b) oraz pierwszy ścisły fundament §5.6(c) z raportu 72
(`72_RAPORT_FALA20_STABILITY_AND_REMAINDER.txt`):

1. **Ogólny próg CFL `3 dt² < ne_min · np_min` i formalna ostrość stałej `12` (§5.6a raportu 72):**
   - `optical_spectral_bound_of_ne_np_min` i `opticalYeeStep_cfl_energy_stable_general`:
     stabilność energetyczna dla oddzielnych dolnych ograniczeń `0 < ne_min ≤ ne` i `0 < np_min ≤ np`.
   - `checkerSign` i `checkerField` (mod szachownicowy `k = (π, π, π)` o polaryzacji `(1, -1, 0)`):
     na dowolnym 3-torusie o parzystych wymiarach (`∀ a, Even (n a)`) zachodzi:
     - `checkerField_divergence_zero`: `divergence checkerField x = 0`,
     - `checkerField_flux_sq_eq_twelve_mul`: `(1/2) ∑ (flux checkerField)² = 12 * ∑ checkerField²` przy `0 < ∑ checkerField²`,
     - `optical_spectral_bound_sharp_even`: w ośrodku jednorodnym `ne ≡ ne₀ > 0`, `np ≡ np₀ > 0`
       stała `12 / (ne₀ * np₀)` jest osiągana z DOKŁADNĄ RÓWNOŚCIĄ.
2. **Całki niewłaściwe (Lebesgue'a na całym `ℝ`) dla obu oszacowań reszty (§5.6b raportu 72):**
   - `shapiroFull_sub_weak_integrable` i `shapiroFull_sub_weak_integral_univ_abs_le`:
     różnica `shapiroFullIntegrand - shapiroIntegrand` jest całkowalna na całym `ℝ` (mimo logarytmicznej
     rozbieżności każdej z całek z osobna) i spełnia `|∫ x : ℝ, (Δt_full - Δt_weak)| ≤ (1 + γ)(|3 - γ| + (1 + γ)/2) π GM² / b`.
   - `deflectionFullIntegrand_integrable` i `deflectionFull_integral_univ_sub_weak_abs_le`:
     pełna funkcja podcałkowa Borna jest całkowalna na całym `ℝ` i spełnia
     `|(∫ x : ℝ, deflectionFullIntegrand) - 2 (1 + γ) GM / b| ≤ 4 (1 + γ)(10 + 7 |γ|) π (GM / b)²`.
3. **Nieliniowe równanie promienia Fermata w ośrodku sferycznie symetrycznym `n(r)` (§5.6c raportu 72):**
   - `IsFermatSphericalRay`: dokładne równanie Eulera–Lagrange'a zasady Fermata `d/ds (n(r) v) = (n'(r)/r) r_vec`
     (bez przybliżenia prostej Borna!).
   - `fermat_bouguer_conserved`: ścisłe zachowanie optycznego momentu pędu (prawo Bouguera)
     `opticalAngularMomentum = n(r) (x vy - y vx) = const`.
   - `fermat_unit_speed_conserved`: z niezmiennika `(n vx)² + (n vy)² - n² = const` wynika ścisłe zachowanie
     parametryzacji łukowej `vx² + vy² = 1` wzdłuż całego zakrzywionego promienia.
   - `fermat_ray_exact_curvature`: ścisła nieliniowa krzywizna promienia
     `vx ay - vy ax = -(n'(r) / (n(r)² r)) * opticalAngularMomentum` (most łączący pełną optykę zakrzywionego
     promienia z granicą Borna z Fali 17–20).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_SharpCFLAndFermatRay

open Real Filter MeasureTheory intervalIntegral
open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants
open SeedCore.L5_OpticalStabilityAndRemainder
open scoped BigOperators

/-! ### 1. Ogólny próg CFL `12 / (ne_min · np_min)` i ścisła ostrość stałej `12` (§5.6a) -/

section SharpCFL
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- **Ogólne ostre ograniczenie spektralne z oddzielnymi granicami `ne_min` i `np_min`:**
dla `0 < ne_min ≤ ne` i `0 < np_min ≤ np` zachodzi
`(1/2) ∑ (flux E)² / np ≤ (12 / (ne_min * np_min)) * ∑ ne E²`. -/
theorem optical_spectral_bound_of_ne_np_min {ne_min np_min : ℝ}
    (hne_min : 0 < ne_min) (hnp_min : 0 < np_min)
    {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne_min ≤ ne a x) (hnp : ∀ a b x, np_min ≤ np a b x) (E : LinkArray n) :
    (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
      (12 / (ne_min * np_min)) * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2) := by
  have hstep1 :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) / np_min := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) hnp_min (hnp a b x)
  have hunit := optical_spectral_bound_of_nmin (n := n) (n_min := 1) (by norm_num)
    (ne := fun _ _ => (1 : ℝ)) (np := fun _ _ _ => (1 : ℝ))
    (fun _ _ => le_refl 1) (fun _ _ _ => le_refl 1) E
  simp only [div_one, one_pow, one_mul] at hunit
  have hstep4 :
      ne_min * (∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) ≤
      ∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    exact mul_le_mul_of_nonneg_right (hne a x) (sq_nonneg _)
  have hcomb1 :
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
      (12 / np_min) * (∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) := by
    have ha : (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
        ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) / np_min := by
      have hm := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa [mul_div_assoc] using hm
    have hb : ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) / np_min ≤
        (12 * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) / np_min :=
      div_le_div_of_nonneg_right hunit hnp_min.le
    simpa [mul_div_assoc, div_mul_eq_mul_div] using le_trans ha hb
  have hcomb2 :
      (12 / np_min) * (∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) ≤
      (12 / (ne_min * np_min)) * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2) := by
    have hcoeff : 0 ≤ 12 / (ne_min * np_min) := by positivity
    have hm := mul_le_mul_of_nonneg_left hstep4 hcoeff
    have heq : (12 / (ne_min * np_min)) * (ne_min * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) =
        (12 / np_min) * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2 := by
      field_simp [hne_min.ne', hnp_min.ne']
    linarith
  exact le_trans hcomb1 hcomb2

/-- **Ogólna stabilność energetyczna CFL dla oddzielnych granic `ne_min` i `np_min`:**
dla `3 * dt² < ne_min * np_min` zachodzi `opticalEnergy(s_k) ≤ opticalEnergy(s_0) / (1 - 3 dt² / (ne_min * np_min))`. -/
theorem opticalYeeStep_cfl_energy_stable_general (dt : ℝ) {ne_min np_min : ℝ}
    (hne_min : 0 < ne_min) (hnp_min : 0 < np_min)
    {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne_min ≤ ne a x) (hnp : ∀ a b x, np_min ≤ np a b x)
    (hSymm : ∀ a b x, np a b x = np b a x)
    (hCFL : 3 * dt ^ 2 < ne_min * np_min)
    (s : LinkArray n × LinkArray n) (k : ℕ) :
    let sk := (opticalYeeStep dt ne np)^[k] s
    opticalEnergy ne np sk.1 sk.2 ≤
      opticalEnergy ne np s.1 s.2 / (1 - 3 * dt ^ 2 / (ne_min * np_min)) := by
  let ω_max : ℝ := Real.sqrt (12 / (ne_min * np_min))
  have hω_sq : ω_max ^ 2 = 12 / (ne_min * np_min) :=
    Real.sq_sqrt (by positivity)
  have hCFL_eq : (ω_max * dt / 2) ^ 2 = 3 * dt ^ 2 / (ne_min * np_min) := by
    have h1 : (ω_max * dt / 2) ^ 2 = ω_max ^ 2 * dt ^ 2 / 4 := by ring
    rw [h1, hω_sq]
    ring
  have hCFL' : (ω_max * dt / 2) ^ 2 < 1 := by
    rw [hCFL_eq]
    exact (div_lt_one (mul_pos hne_min hnp_min)).mpr hCFL
  have hst := opticalYeeStep_energy_stable_of_spectral_bound dt ω_max
    (fun a x => lt_of_lt_of_le hne_min (hne a x))
    (fun a b x => le_trans hnp_min.le (hnp a b x))
    hSymm
    (fun E => by rw [hω_sq]; exact optical_spectral_bound_of_ne_np_min hne_min hnp_min hne hnp E)
    hCFL' s k
  simpa only [hCFL_eq] using hst

/-- Znak szachownicowy `(-1)^(x₀ + x₁ + x₂)` na 3-torusie `Sites n` (mod narożny `k = (π, π, π)`). -/
def checkerSign (x : Sites n) : ℝ :=
  (-1 : ℝ) ^ ((x 0).val + (x 1).val + (x 2).val)

/-- Bezdywergencyjne pole szachownicowe w narożniku strefy Brillouina `k = (π, π, π)`
o polaryzacji `(1, -1, 0)` (prostopadłej do `(1, 1, 1)`). -/
def checkerField : LinkArray n :=
  fun a x => if a = 0 then checkerSign x else if a = 1 then -checkerSign x else 0

private lemma neg_one_pow_succ_mod_even {N m : ℕ} (hEven : Even N) (hm : m < N) :
    (-1 : ℝ) ^ ((m + 1) % N) = -((-1 : ℝ) ^ m) := by
  by_cases hlt : m + 1 < N
  · rw [Nat.mod_eq_of_lt hlt, pow_succ]; ring
  · have heq : m + 1 = N := by omega
    rw [heq, Nat.mod_self, pow_zero]
    obtain ⟨k, hk⟩ := hEven
    have hodd : Odd m := ⟨k - 1, by omega⟩
    rw [hodd.neg_one_pow]
    ring

private lemma checkerSign_after (hEven : ∀ a : Fin 3, Even (n a)) (a : Fin 3) (x : Sites n) :
    checkerSign (after a x) = -checkerSign x := by
  have hprod (y : Sites n) :
      checkerSign y = (-1 : ℝ) ^ (y 0).val * (-1 : ℝ) ^ (y 1).val * (-1 : ℝ) ^ (y 2).val := by
    unfold checkerSign
    rw [pow_add, pow_add]
  rw [hprod, hprod]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  · have h0 : (after 0 x 0).val = ((x 0).val + 1) % n 0 := by
      simp [after]; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have h1 : (after 0 x 1).val = (x 1).val := by simp [after]
    have h2 : (after 0 x 2).val = (x 2).val := by simp [after]
    rw [h0, h1, h2, neg_one_pow_succ_mod_even (hEven 0) (x 0).isLt]; ring
  · have h0 : (after 1 x 0).val = (x 0).val := by simp [after]
    have h1 : (after 1 x 1).val = ((x 1).val + 1) % n 1 := by
      simp [after]; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have h2 : (after 1 x 2).val = (x 2).val := by simp [after]
    rw [h0, h1, h2, neg_one_pow_succ_mod_even (hEven 1) (x 1).isLt]; ring
  · have h0 : (after 2 x 0).val = (x 0).val := by simp [after]
    have h1 : (after 2 x 1).val = (x 1).val := by simp [after]
    have h2 : (after 2 x 2).val = ((x 2).val + 1) % n 2 := by
      simp [after]; rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [h0, h1, h2, neg_one_pow_succ_mod_even (hEven 2) (x 2).isLt]; ring

private lemma checkerSign_before (hEven : ∀ a : Fin 3, Even (n a)) (a : Fin 3) (x : Sites n) :
    checkerSign (before a x) = -checkerSign x := by
  have h := checkerSign_after hEven a (before a x)
  rw [after_before] at h
  linarith

private lemma checkerField_after (hEven : ∀ a : Fin 3, Even (n a)) (a b : Fin 3) (x : Sites n) :
    checkerField (n := n) a (after b x) = -checkerField (n := n) a x := by
  unfold checkerField
  fin_cases a <;> simp [checkerSign_after hEven b x]

/-- Na dowolnym parzystym 3-torusie pole `checkerField` jest ściśle bezdywergencyjne (`div = 0`). -/
theorem checkerField_divergence_zero (hEven : ∀ a : Fin 3, Even (n a)) (x : Sites n) :
    divergence (checkerField (n := n)) x = 0 := by
  unfold divergence diff checkerField
  simp (config := { decide := true }) only [Fin.sum_univ_three, Fin.isValue, ite_true, ite_false]
  rw [checkerSign_before hEven 0 x, checkerSign_before hEven 1 x]
  ring

/-- **Formalna ostrość stałej `12` w ograniczeniu spektralnym na dowolnym parzystym 3-torusie:**
`(1/2) ∑ (flux checkerField)² = 12 * ∑ checkerField²` oraz `0 < ∑ checkerField²`. -/
theorem checkerField_flux_sq_eq_twelve_mul (hEven : ∀ a : Fin 3, Even (n a)) :
    (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux (checkerField (n := n)) a b x) ^ 2) =
      12 * (∑ a : Fin 3, ∑ x : Sites n, (checkerField (n := n) a x) ^ 2) ∧
    0 < ∑ a : Fin 3, ∑ x : Sites n, (checkerField (n := n) a x) ^ 2 := by
  have hdiv0 : (∑ x : Sites n, (divergence (checkerField (n := n)) x) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [checkerField_divergence_zero hEven x, zero_pow (by norm_num)]
  have hdiff :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
        (checkerField (n := n) a (after b x) - checkerField (n := n) a x) ^ 2) =
      12 * (∑ a : Fin 3, ∑ x : Sites n, (checkerField (n := n) a x) ^ 2) := by
    have hpt (a b : Fin 3) (x : Sites n) :
        (checkerField (n := n) a (after b x) - checkerField (n := n) a x) ^ 2 =
        4 * (checkerField (n := n) a x) ^ 2 := by
      rw [checkerField_after hEven a b x]; ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have hpos : 0 < ∑ a : Fin 3, ∑ x : Sites n, (checkerField (n := n) a x) ^ 2 := by
    have h0 : (checkerField (n := n) 0 (0 : Sites n)) ^ 2 = 1 := by
      unfold checkerField checkerSign; simp
    have hle_inner : (checkerField (n := n) 0 (0 : Sites n)) ^ 2 ≤
        ∑ x : Sites n, (checkerField (n := n) 0 x) ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg _) (Finset.mem_univ (0 : Sites n))
    have hle_outer : (∑ x : Sites n, (checkerField (n := n) 0 x) ^ 2) ≤
        ∑ a : Fin 3, ∑ x : Sites n, (checkerField (n := n) a x) ^ 2 :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun x _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
    linarith
  refine ⟨?_, hpos⟩
  have hid := flux_sq_add_div_sq_eq_diff_sq (checkerField (n := n))
  rw [hdiv0, add_zero, hdiff] at hid
  exact hid

/-- **Ostrość stałej `12 / (ne₀ * np₀)` (w tym `12 / n₀²`) w jednorodnym ośrodku na dowolnym parzystym 3-torusie:**
dla niezerowego pola `checkerField` ograniczenie z `optical_spectral_bound_of_ne_np_min` osiąga DOKŁADNĄ równość. -/
theorem optical_spectral_bound_sharp_even (hEven : ∀ a : Fin 3, Even (n a))
    {ne₀ np₀ : ℝ} (hne₀ : 0 < ne₀) (hnp₀ : 0 < np₀) :
    (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
        (flux (checkerField (n := n)) a b x) ^ 2 / np₀) =
      (12 / (ne₀ * np₀)) * (∑ a : Fin 3, ∑ x : Sites n, ne₀ * (checkerField (n := n) a x) ^ 2) := by
  have h12 := (checkerField_flux_sq_eq_twelve_mul hEven).1
  have hdiv :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux (checkerField (n := n)) a b x) ^ 2 / np₀) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux (checkerField (n := n)) a b x) ^ 2) / np₀ := by
    simp only [Finset.sum_div]
  have hmul :
      (∑ a : Fin 3, ∑ x : Sites n, ne₀ * (checkerField (n := n) a x) ^ 2) =
      ne₀ * (∑ a : Fin 3, ∑ x : Sites n, (checkerField (n := n) a x) ^ 2) := by
    simp only [← Finset.mul_sum]
  rw [hdiv, hmul, ← mul_div_assoc, h12]
  field_simp [hne₀.ne', hnp₀.ne']

end SharpCFL

/-! ### 2. Granice `L → ∞` (całki Lebesgue'a na całym `ℝ`) dla obu oszacowań reszty (§5.6b) -/

private lemma integrable_inv_sq_add_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => (x ^ 2 + b ^ 2)⁻¹) volume := by
  have h := (integrable_inv_one_add_sq.comp_div hb.ne').const_mul (b ^ 2)⁻¹
  refine h.congr (Eventually.of_forall fun x => ?_)
  have hpos : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  field_simp [hb.ne', hpos, hb2]
  ring

private lemma phi_range_of_weak {GM b : ℝ} (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) (x : ℝ) :
    -(1 / 4 : ℝ) ≤ -GM / Real.sqrt (x ^ 2 + b ^ 2) ∧ -GM / Real.sqrt (x ^ 2 + b ^ 2) ≤ 0 := by
  have hrpos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrge : b ≤ Real.sqrt (x ^ 2 + b ^ 2) := by
    have h := Real.sqrt_le_sqrt (show b ^ 2 ≤ x ^ 2 + b ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hb.le] at h
  refine ⟨?_, ?_⟩
  · have h1 : GM / Real.sqrt (x ^ 2 + b ^ 2) ≤ 1 / 4 := by rw [div_le_iff₀ hrpos]; linarith
    rw [neg_div]; linarith
  · have h1 : 0 ≤ GM / Real.sqrt (x ^ 2 + b ^ 2) := div_nonneg hGM hrpos.le
    rw [neg_div]; linarith

/-- **Całkowalność różnicy Shapiro na całym `ℝ`:**
mimo że każda z całek `shapiroFullIntegrand` i `shapiroIntegrand` osobno rozbiega się logarytmicznie,
ich różnica jest ściśle całkowalna w sensie Lebesgue'a na całym `ℝ`. -/
theorem shapiroFull_sub_weak_integrable {γ GM b : ℝ}
    (hγ : -1 ≤ γ) (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) :
    Integrable (fun x : ℝ => shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x) volume := by
  let C : ℝ := (1 + γ) * (|3 - γ| + (1 + γ) / 2)
  have hdom : Integrable (fun x : ℝ => (C * GM ^ 2) * (x ^ 2 + b ^ 2)⁻¹) volume :=
    (integrable_inv_sq_add_sq hb).const_mul (C * GM ^ 2)
  have hcont : Continuous (fun x : ℝ => shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x) := by
    have hrad : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + b ^ 2)) :=
      ((continuous_pow 2).add continuous_const).sqrt
    have hphi : Continuous (fun x : ℝ => -GM / Real.sqrt (x ^ 2 + b ^ 2)) :=
      continuous_const.div hrad fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum : Continuous (fun x : ℝ => 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.sub (continuous_const.mul hphi)
    have hden : Continuous (fun x : ℝ => 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.add (continuous_const.mul hphi)
    have hfull : Continuous (shapiroFullIntegrand γ GM b) := by
      unfold shapiroFullIntegrand opticalIndex
      exact ((hnum.div hden fun x => (show 0 < 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) by
        linarith [(phi_range_of_weak hGM hb hWeak x).1]).ne').sqrt).sub continuous_const
    have hweak : Continuous (shapiroIntegrand γ GM b) := by
      unfold shapiroIntegrand
      exact continuous_const.div hrad fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hfull.sub hweak
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hpr := phi_range_of_weak hGM hb hWeak x
  have hbd := opticalIndex_sub_linear_abs_le hγ hpr.1 hpr.2
  have hlhs : shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x =
      opticalIndex γ (-GM / Real.sqrt (x ^ 2 + b ^ 2)) -
        (1 - (1 + γ) * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) := by
    unfold shapiroFullIntegrand shapiroIntegrand; ring
  have hsq : (-GM / Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = GM ^ 2 * (x ^ 2 + b ^ 2)⁻¹ := by
    rw [div_pow, neg_sq, Real.sq_sqrt (by positivity), div_eq_mul_inv]
  rw [Real.norm_eq_abs, hlhs]
  simpa only [C, hsq, mul_assoc] using hbd

/-- **Granica `L → ∞` (całka Lebesgue'a na całym `ℝ`) oszacowania reszty opóźnienia Shapiro (§5.6b):**
`|∫ x : ℝ, (shapiroFullIntegrand - shapiroIntegrand)| ≤ (1 + γ)(|3 - γ| + (1 + γ)/2) · π · GM² / b`. -/
theorem shapiroFull_sub_weak_integral_univ_abs_le {γ GM b : ℝ}
    (hγ : -1 ≤ γ) (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) :
    |∫ x : ℝ, (shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x)| ≤
      (1 + γ) * (|3 - γ| + (1 + γ) / 2) * Real.pi * GM ^ 2 / b := by
  have hint := shapiroFull_sub_weak_integrable hγ hGM hb hWeak
  have ht1 := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have ht_abs :
      Tendsto (fun L : ℝ => |∫ x in (-L)..L, (shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x)|)
        atTop (nhds |∫ x : ℝ, (shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x)|) :=
    (continuous_abs.tendsto _).comp ht1
  have hcont_full : Continuous (shapiroFullIntegrand γ GM b) := by
    have hrad : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + b ^ 2)) :=
      ((continuous_pow 2).add continuous_const).sqrt
    have hphi : Continuous (fun x : ℝ => -GM / Real.sqrt (x ^ 2 + b ^ 2)) :=
      continuous_const.div hrad fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum : Continuous (fun x : ℝ => 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.sub (continuous_const.mul hphi)
    have hden : Continuous (fun x : ℝ => 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.add (continuous_const.mul hphi)
    unfold shapiroFullIntegrand opticalIndex
    exact ((hnum.div hden fun x => (show 0 < 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) by
      linarith [(phi_range_of_weak hGM hb hWeak x).1]).ne').sqrt).sub continuous_const
  have hcont_weak : Continuous (shapiroIntegrand γ GM b) := by
    unfold shapiroIntegrand
    exact continuous_const.div (((continuous_pow 2).add continuous_const).sqrt)
      fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
  refine le_of_tendsto ht_abs ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with L hL
  rw [intervalIntegral.integral_sub (hcont_full.intervalIntegrable (-L) L)
        (hcont_weak.intervalIntegrable (-L) L)]
  exact shapiroFull_sub_weak_abs_le hγ hGM hb hWeak hL

/-- **Całkowalność pełnej funkcji podcałkowej kąta ugięcia na całym `ℝ`:**
dla `-1 ≤ γ`, `0 ≤ GM`, `0 < b`, `4 GM ≤ b` funkcja `deflectionFullIntegrand γ GM b` jest całkowalna na `ℝ`. -/
theorem deflectionFullIntegrand_integrable {γ GM b : ℝ}
    (hγ : -1 ≤ γ) (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) :
    Integrable (deflectionFullIntegrand γ GM b) volume := by
  let C : ℝ := 4 * (1 + γ) * (10 + 7 * |γ|)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith [abs_nonneg γ])
  have hdom : Integrable (fun x : ℝ => (C * GM ^ 2 / b) * (x ^ 2 + b ^ 2)⁻¹) volume :=
    (integrable_inv_sq_add_sq hb).const_mul (C * GM ^ 2 / b)
  have hrad : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + b ^ 2)) :=
    ((continuous_pow 2).add continuous_const).sqrt
  have hphi : Continuous (fun x : ℝ => -GM / Real.sqrt (x ^ 2 + b ^ 2)) :=
    continuous_const.div hrad fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hnum : Continuous (fun x : ℝ => 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
    continuous_const.sub (continuous_const.mul hphi)
  have hden : Continuous (fun x : ℝ => 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
    continuous_const.add (continuous_const.mul hphi)
  have hidx : Continuous (fun x : ℝ => opticalIndex γ (-GM / Real.sqrt (x ^ 2 + b ^ 2))) := by
    unfold opticalIndex
    exact (hnum.div hden fun x => (show 0 < 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) by
      linarith [(phi_range_of_weak hGM hb hWeak x).1]).ne').sqrt
  have hcont_full : Continuous (deflectionFullIntegrand γ GM b) := by
    unfold deflectionFullIntegrand
    have hfac1 : Continuous (fun x : ℝ => (1 + γ) /
        ((1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) ^ 2 *
          opticalIndex γ (-GM / Real.sqrt (x ^ 2 + b ^ 2)))) :=
      continuous_const.div ((hden.pow 2).mul hidx) fun x => by
        have hpr := phi_range_of_weak hGM hb hWeak x
        have h1 : 0 < 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) := by linarith [hpr.1]
        have h2 : 0 < 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) := by nlinarith [hpr.1, hpr.2]
        have h3 : 0 < opticalIndex γ (-GM / Real.sqrt (x ^ 2 + b ^ 2)) := by
          unfold opticalIndex; exact Real.sqrt_pos.mpr (div_pos h2 h1)
        exact mul_ne_zero (pow_ne_zero 2 h1.ne') h3.ne'
    have hfac2 : Continuous (fun x : ℝ => GM * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) :=
      continuous_const.div (hrad.pow 3) fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hfac1.mul hfac2
  have hcont_weak : Continuous (deflectionIntegrand γ GM b) := by
    unfold deflectionIntegrand
    exact continuous_const.div (hrad.pow 3) fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdiff_int : Integrable (fun x : ℝ => deflectionFullIntegrand γ GM b x - deflectionIntegrand γ GM b x) volume := by
    refine hdom.mono' (hcont_full.sub hcont_weak).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    let r : ℝ := Real.sqrt (x ^ 2 + b ^ 2)
    let Φ : ℝ := -GM / r
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hpr := phi_range_of_weak hGM hb hWeak x
    have hbd := opticalIndex_deriv_sub_linear_abs_le hγ hpr.1 hpr.2
    have hfac_eq :
        deflectionFullIntegrand γ GM b x - deflectionIntegrand γ GM b x =
        -(((-(1 + γ) / ((1 + 2 * Φ) ^ 2 * opticalIndex γ Φ)) - (-(1 + γ))) * (GM * b / r ^ 3)) := by
      unfold deflectionFullIntegrand deflectionIntegrand
      dsimp only [r, Φ]
      ring
    have hGMb : 0 ≤ GM * b / r ^ 3 := div_nonneg (mul_nonneg hGM hb.le) (pow_pos hrpos 3).le
    rw [Real.norm_eq_abs, hfac_eq, abs_neg, abs_mul, abs_of_nonneg hGMb]
    have hmul : |(-(1 + γ) / ((1 + 2 * Φ) ^ 2 * opticalIndex γ Φ)) - (-(1 + γ))| * (GM * b / r ^ 3) ≤
        C * |Φ| * (GM * b / r ^ 3) := mul_le_mul_of_nonneg_right hbd hGMb
    have hΦabs : |Φ| = GM / r := by
      dsimp only [Φ]
      rw [abs_of_nonpos hpr.2]; ring
    have hr4 : r * r ^ 3 = (x ^ 2 + b ^ 2) ^ 2 := by
      calc r * r ^ 3 = (r ^ 2) ^ 2 := by ring
        _ = (x ^ 2 + b ^ 2) ^ 2 := by rw [hr2]
    have hsimp : C * |Φ| * (GM * b / r ^ 3) = C * GM ^ 2 * (b / (x ^ 2 + b ^ 2) ^ 2) := by
      rw [hΦabs, ← hr4]
      field_simp [hrpos.ne']
    have hb_le : b / (x ^ 2 + b ^ 2) ^ 2 ≤ (1 / b) * (x ^ 2 + b ^ 2)⁻¹ := by
      have hxb_pos : 0 < x ^ 2 + b ^ 2 := by positivity
      have hb2_le : b ^ 2 ≤ x ^ 2 + b ^ 2 := by nlinarith
      rw [one_div, ← mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hxb_pos 2) (mul_pos hb hxb_pos)]
      nlinarith
    have hfinal : C * GM ^ 2 * (b / (x ^ 2 + b ^ 2) ^ 2) ≤ (C * GM ^ 2 / b) * (x ^ 2 + b ^ 2)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left hb_le (mul_nonneg hC (sq_nonneg GM))
      have heq : C * GM ^ 2 * (1 / b * (x ^ 2 + b ^ 2)⁻¹) = (C * GM ^ 2 / b) * (x ^ 2 + b ^ 2)⁻¹ := by ring
      linarith
    rw [hsimp] at hmul
    exact le_trans hmul hfinal
  have hsum := hdiff_int.add
    (SeedCore.L5_BargmannCounterexampleAndOpticsLink.deflectionIntegrand_integrable γ GM hb)
  refine hsum.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, sub_add_cancel]

/-- **Granica `L → ∞` (całka Lebesgue'a na całym `ℝ`) oszacowania reszty kąta ugięcia (§5.6b):**
`|(∫ x : ℝ, deflectionFullIntegrand γ GM b x) - 2 (1 + γ) GM / b| ≤ 4 (1 + γ)(10 + 7 |γ|) · π · (GM / b)²`. -/
theorem deflectionFull_integral_univ_sub_weak_abs_le {γ GM b : ℝ}
    (hγ : -1 ≤ γ) (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) :
    |(∫ x : ℝ, deflectionFullIntegrand γ GM b x) - 2 * (1 + γ) * GM / b| ≤
      4 * (1 + γ) * (10 + 7 * |γ|) * Real.pi * (GM / b) ^ 2 := by
  have hint_full := deflectionFullIntegrand_integrable hγ hGM hb hWeak
  have hint_weak := SeedCore.L5_BargmannCounterexampleAndOpticsLink.deflectionIntegrand_integrable γ GM hb
  have ht_full := intervalIntegral_tendsto_integral hint_full tendsto_neg_atTop_atBot tendsto_id
  have ht_weak := intervalIntegral_tendsto_integral hint_weak tendsto_neg_atTop_atBot tendsto_id
  have ht_sub := ht_full.sub ht_weak
  rw [SeedCore.L5_BargmannCounterexampleAndOpticsLink.deflection_integral_univ γ GM hb] at ht_sub
  have ht_abs :
      Tendsto (fun L : ℝ => |deflectionFullIntegral γ GM b L - deflectionIntegral γ GM b L|)
        atTop (nhds |(∫ x : ℝ, deflectionFullIntegrand γ GM b x) - 2 * (1 + γ) * GM / b|) :=
    (continuous_abs.tendsto _).comp ht_sub
  refine le_of_tendsto ht_abs ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with L hL
  exact deflectionFull_sub_weak_abs_le hγ hGM hb hWeak hL

/-! ### 3. Nieliniowe równanie promienia Fermata w ośrodku sferycznie symetrycznym `n(r)` (§5.6c) -/

/-- **Dokładne równanie Eulera–Lagrange'a zasady Fermata dla zakrzywionego promienia `(x(s), y(s))`
w ośrodku sferycznie symetrycznym `n(r)` (bez przybliżenia prostej Borna!):**
`d/ds [n(r(s)) · v(s)] = (n'(r(s)) / r(s)) · r_vec(s)`. -/
def IsFermatSphericalRay (nRef nRef' : ℝ → ℝ) (x y vx vy : ℝ → ℝ) : Prop :=
  ∀ s : ℝ,
    let r : ℝ := Real.sqrt ((x s) ^ 2 + (y s) ^ 2)
    0 < r ∧ nRef r ≠ 0 ∧
    HasDerivAt x (vx s) s ∧ HasDerivAt y (vy s) s ∧
    HasDerivAt (fun t => nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) * vx t) (nRef' r / r * x s) s ∧
    HasDerivAt (fun t => nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) * vy t) (nRef' r / r * y s) s

/-- Optyczny moment pędu promienia (niezmiennik Bouguera / uogólnione prawo Snella w symetrii sferycznej):
`L_opt(s) = n(r(s)) · (x(s) vy(s) - y(s) vx(s))`. -/
def opticalAngularMomentum (nRef : ℝ → ℝ) (x y vx vy : ℝ → ℝ) (s : ℝ) : ℝ :=
  nRef (Real.sqrt ((x s) ^ 2 + (y s) ^ 2)) * (x s * vy s - y s * vx s)

/-- **Ścisłe prawo zachowania Bouguera (optyczny moment pędu promienia Fermata):**
wzdłuż dowolnego nieliniowego promienia Fermata w dowolnym ośrodku sferycznie symetrycznym `n(r)`
wielkość `L_opt(s) = n(r(s)) (x(s) vy(s) - y(s) vx(s))` jest dokładnie stała dla wszystkich `s₁, s₂ : ℝ`. -/
theorem fermat_bouguer_conserved {nRef nRef' : ℝ → ℝ} {x y vx vy : ℝ → ℝ}
    (hRay : IsFermatSphericalRay nRef nRef' x y vx vy) (s₁ s₂ : ℝ) :
    opticalAngularMomentum nRef x y vx vy s₁ = opticalAngularMomentum nRef x y vx vy s₂ := by
  have hEq : opticalAngularMomentum nRef x y vx vy =
      fun t => x t * (nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) * vy t) -
               y t * (nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) * vx t) := by
    funext t; unfold opticalAngularMomentum; ring
  have hrate (s : ℝ) : HasDerivAt (opticalAngularMomentum nRef x y vx vy) 0 s := by
    obtain ⟨_, _, hx, hy, hpx, hpy⟩ := hRay s
    rw [hEq]
    have hd := (hx.mul hpy).sub (hy.mul hpx)
    refine hd.congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) s₁ s₂

/-- **Ścisłe zachowanie parametryzacji łukowej (`vx² + vy² = 1`) wzdłuż zakrzywionego promienia Fermata:**
ponieważ `d/ds [(n vx)² + (n vy)² - n²] = 0`, warunek `vx(s₀)² + vy(s₀)² = 1` w dowolnym punkcie `s₀`
wymusza `vx(s)² + vy(s)² = 1` dla wszystkich `s : ℝ`. -/
theorem fermat_unit_speed_conserved {nRef nRef' : ℝ → ℝ} {x y vx vy : ℝ → ℝ}
    (hRay : IsFermatSphericalRay nRef nRef' x y vx vy)
    (hnDeriv : ∀ r : ℝ, 0 < r → HasDerivAt nRef (nRef' r) r)
    {s₀ : ℝ} (hUnit0 : vx s₀ ^ 2 + vy s₀ ^ 2 = 1) (s : ℝ) :
    vx s ^ 2 + vy s ^ 2 = 1 := by
  let E : ℝ → ℝ := fun t =>
    (nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) * vx t) ^ 2 +
    (nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) * vy t) ^ 2 -
    (nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) ^ 2
  have hrate (t : ℝ) : HasDerivAt E 0 t := by
    obtain ⟨hrpos, _, hx, hy, hpx, hpy⟩ := hRay t
    have hrad2 : HasDerivAt (fun u => (x u) ^ 2 + (y u) ^ 2) (2 * x t * vx t + 2 * y t * vy t) t := by
      have d1 := (hx.pow 2).add (hy.pow 2)
      refine d1.congr_deriv ?_; ring
    have hr2_ne : (x t) ^ 2 + (y t) ^ 2 ≠ 0 := by
      have hsq : (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) ^ 2 = (x t) ^ 2 + (y t) ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_pos_of_pos hrpos]
    have hrad : HasDerivAt (fun u => Real.sqrt ((x u) ^ 2 + (y u) ^ 2))
        ((x t * vx t + y t * vy t) / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) t := by
      have d1 := hrad2.sqrt hr2_ne
      refine d1.congr_deriv ?_
      field_simp [hrpos.ne']
    have hn : HasDerivAt (fun u => nRef (Real.sqrt ((x u) ^ 2 + (y u) ^ 2)))
        (nRef' (Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) *
          ((x t * vx t + y t * vy t) / Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) t :=
      (hnDeriv _ hrpos).comp t hrad
    have dE := ((hpx.pow 2).add (hpy.pow 2)).sub (hn.pow 2)
    refine dE.congr_deriv ?_
    ring
  have hconst : E s = E s₀ :=
    is_const_of_deriv_eq_zero
      (fun t => (hrate t).differentiableAt) (fun t => (hrate t).deriv) s s₀
  have hE0 : E s₀ = 0 := by
    dsimp only [E]
    have hfac : (nRef (Real.sqrt ((x s₀) ^ 2 + (y s₀) ^ 2)) * vx s₀) ^ 2 +
        (nRef (Real.sqrt ((x s₀) ^ 2 + (y s₀) ^ 2)) * vy s₀) ^ 2 -
        (nRef (Real.sqrt ((x s₀) ^ 2 + (y s₀) ^ 2))) ^ 2 =
        (nRef (Real.sqrt ((x s₀) ^ 2 + (y s₀) ^ 2))) ^ 2 * (vx s₀ ^ 2 + vy s₀ ^ 2 - 1) := by ring
    rw [hfac, hUnit0]; ring
  rw [hE0] at hconst
  obtain ⟨_, hn_ne, _, _, _, _⟩ := hRay s
  have hfac_s : (nRef (Real.sqrt ((x s) ^ 2 + (y s) ^ 2))) ^ 2 * (vx s ^ 2 + vy s ^ 2 - 1) = 0 := by
    dsimp only [E] at hconst
    linarith [hconst]
  have hsq_ne : (nRef (Real.sqrt ((x s) ^ 2 + (y s) ^ 2))) ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
  have hsub0 : vx s ^ 2 + vy s ^ 2 - 1 = 0 := (mul_eq_zero.mp hfac_s).resolve_left hsq_ne
  linarith

/-- **Dokładna nieliniowa krzywizna (tempo skrętu) zakrzywionego promienia Fermata (§5.6c):**
dla dowolnego promienia Fermata w ośrodku sferycznie symetrycznym `n(r)` zachodzi ŚCIŚLE:
`vx(s) ay(s) - vy(s) ax(s) = -(n'(r(s)) / (n(r(s))² · r(s))) * opticalAngularMomentum`.
W granicy słabego pola (`n ≈ 1`, `L_opt ≈ -b`) daje to wprost `+n'(r) b / r = -deflectionIntegrand`. -/
theorem fermat_ray_exact_curvature {nRef nRef' : ℝ → ℝ} {x y vx vy : ℝ → ℝ}
    (hRay : IsFermatSphericalRay nRef nRef' x y vx vy)
    {s dn ax ay : ℝ}
    (hdn : HasDerivAt (fun t => nRef (Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) dn s)
    (hax : HasDerivAt vx ax s) (hay : HasDerivAt vy ay s) :
    let r : ℝ := Real.sqrt ((x s) ^ 2 + (y s) ^ 2)
    vx s * ay - vy s * ax =
      -(nRef' r / ((nRef r) ^ 2 * r)) * opticalAngularMomentum nRef x y vx vy s := by
  intro r
  obtain ⟨hrpos, hn_ne, _, _, hpx, hpy⟩ := hRay s
  have hprod_x : dn * vx s + nRef r * ax = nRef' r / r * x s :=
    (hdn.mul hax).unique hpx
  have hprod_y : dn * vy s + nRef r * ay = nRef' r / r * y s :=
    (hdn.mul hay).unique hpy
  have hcross : nRef r * (vx s * ay - vy s * ax) = -(nRef' r / r) * (x s * vy s - y s * vx s) := by
    linear_combination vx s * hprod_y - vy s * hprod_x
  unfold opticalAngularMomentum
  change vx s * ay - vy s * ax = -(nRef' r / ((nRef r) ^ 2 * r)) * (nRef r * (x s * vy s - y s * vx s))
  have hrhs : -(nRef' r / ((nRef r) ^ 2 * r)) * (nRef r * (x s * vy s - y s * vx s)) =
      (-(nRef' r / r) * (x s * vy s - y s * vx s)) / nRef r := by
    field_simp [hn_ne, hrpos.ne']
  rw [hrhs, ← hcross, mul_div_cancel_left₀ _ hn_ne]

#print axioms optical_spectral_bound_of_ne_np_min
#print axioms opticalYeeStep_cfl_energy_stable_general
#print axioms checkerField_divergence_zero
#print axioms checkerField_flux_sq_eq_twelve_mul
#print axioms optical_spectral_bound_sharp_even
#print axioms shapiroFull_sub_weak_integrable
#print axioms shapiroFull_sub_weak_integral_univ_abs_le
#print axioms deflectionFullIntegrand_integrable
#print axioms deflectionFull_integral_univ_sub_weak_abs_le
#print axioms fermat_bouguer_conserved
#print axioms fermat_unit_speed_conserved
#print axioms fermat_ray_exact_curvature

end SeedCore.L5_SharpCFLAndFermatRay

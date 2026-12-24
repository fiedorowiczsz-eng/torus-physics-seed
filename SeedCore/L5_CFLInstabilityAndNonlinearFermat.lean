import SeedCore.L5_SharpCFLAndFermatRay

/-!
# SeedCore.L5_CFLInstabilityAndNonlinearFermat — Eksponencjalna niestabilność powyżej progu CFL (`3 dt² > ne₀ np₀`), nieparzystość `ln(opticalIndex 1 Φ)` oraz podstawienie `opticalIndex` do nieliniowej zasady Fermata

Fala 22 — zamyka wprost punkt §5.5(a) oraz podstawienie `opticalIndex` i analizę znaku krzywizny
z §5.5(b) i §6 raportu 75 (`75_RAPORT_FALA21_SHARP_CFL_FERMAT.txt`):

1. **Formalna niestabilność `opticalYeeStep` powyżej ostrego progu CFL (§5.5a raportu 75):**
   - `checkerField_eigenmode`: na dowolnym parzystym 3-torusie w jednorodnym ośrodku `ne₀, np₀ > 0`
     mod szachownicowy `checkerField` jest dokładnym modem własnym z wartością własną `12 / (ne₀ * np₀)`.
   - `opticalYeeStep_eigenmode_unstable_one_step` i `opticalYeeStep_eigenmode_unstable_iter`:
     dla dowolnego modu własnego `P` z `ω² dt² > 4` istnieje dokładny wektor własny `(P, α • P)`
     o wartości własnej `-ρ` (`ρ > 1`), rosnący jak `(-ρ)^k`.
   - `opticalEnergy_scale`: jednorodność kwadratowa `opticalEnergy ne np (c • A) (c • E) = c² * opticalEnergy ne np A E`.
   - `opticalYeeStep_cfl_unstable_even`: dla DOWOLNEGO parzystego 3-torusa, `ne₀, np₀ > 0` i `3 dt² > ne₀ * np₀`
     istnieje stan początkowy o dodatniej energii, dla którego `opticalEnergy (opticalYeeStep^[k] s₀) → +∞`.
     Razem z Falą 21 zamyka to próg CFL `3 dt² = ne₀ * np₀` z OBU stron (stabilność poniżej, rozbieżność powyżej).
2. **Nieparzystość `ln n` dla OTW (`γ = 1`) oraz podstawienie `opticalIndex` do nieliniowej zasady Fermata (§5.5b, §6):**
   - `log_opticalIndex_gr_odd`: dla `-(1/2) < Φ < 1/2` zachodzi dokładnie
     `Real.log (opticalIndex 1 (-Φ)) = -Real.log (opticalIndex 1 Φ)` (formalizacja uwagi §6 raportu 75 i §10 raportu 67).
   - `opticalIndex_radial_hasDerivAt`: ścisła pochodna radialna `d/dr [opticalIndex γ (-GM / r)]`.
   - `fermat_ray_opticalIndex_curvature` i `fermat_ray_opticalIndex_bends_toward_mass`:
     podstawienie `opticalIndex γ (-GM / r)` do `fermat_ray_exact_curvature`; dla `-1 < γ`, `0 < GM`
     i `L_opt < 0` krzywizna nieliniowego promienia jest ściśle ujemna (przyciąganie ku masie w każdym punkcie toru).
   - `fermat_ray_nordstrom_straight`: dla teorii Nordströma (`γ = -1`, `n(r) ≡ 1`, `n'(r) ≡ 0`) każdy nieliniowy
     promień Fermata jest dokładnie linią prostą `x(s) = x(0) + vx(0) s`, `y(s) = y(0) + vy(0) s`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_CFLInstabilityAndNonlinearFermat

open Real Filter
open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_OpticalStabilityAndRemainder
open SeedCore.L5_SharpCFLAndFermatRay
open scoped BigOperators

/-! ### 1. `checkerField` jako dokładny mod własny i eksponencjalna niestabilność powyżej CFL (§5.5a) -/

section CFLInstability
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

private lemma neg_one_pow_succ_mod_even_f22 {N m : ℕ} (hEven : Even N) (hm : m < N) :
    (-1 : ℝ) ^ ((m + 1) % N) = -((-1 : ℝ) ^ m) := by
  by_cases hlt : m + 1 < N
  · rw [Nat.mod_eq_of_lt hlt, pow_succ]; ring
  · have heq : m + 1 = N := by omega
    rw [heq, Nat.mod_self, pow_zero]
    obtain ⟨k, hk⟩ := hEven
    have hodd : Odd m := ⟨k - 1, by omega⟩
    rw [hodd.neg_one_pow]
    ring

private lemma checkerSign_after_f22 (hEven : ∀ a : Fin 3, Even (n a)) (a : Fin 3) (x : Sites n) :
    checkerSign (after a x) = -checkerSign x := by
  have hprod (y : Sites n) :
      checkerSign y = (-1 : ℝ) ^ (y 0).val * (-1 : ℝ) ^ (y 1).val * (-1 : ℝ) ^ (y 2).val := by
    unfold checkerSign
    rw [pow_add, pow_add]
  rw [hprod, hprod]
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  · have h0 : (after 0 x 0).val = ((x 0).val + 1) % n 0 := by
      simp [after, Fin.val_add, Nat.add_mod_mod]
    have h1 : (after 0 x 1).val = (x 1).val := by simp [after]
    have h2 : (after 0 x 2).val = (x 2).val := by simp [after]
    rw [h0, h1, h2, neg_one_pow_succ_mod_even_f22 (hEven 0) (x 0).isLt]; ring
  · have h0 : (after 1 x 0).val = (x 0).val := by simp [after]
    have h1 : (after 1 x 1).val = ((x 1).val + 1) % n 1 := by
      simp [after, Fin.val_add, Nat.add_mod_mod]
    have h2 : (after 1 x 2).val = (x 2).val := by simp [after]
    rw [h0, h1, h2, neg_one_pow_succ_mod_even_f22 (hEven 1) (x 1).isLt]; ring
  · have h0 : (after 2 x 0).val = (x 0).val := by simp [after]
    have h1 : (after 2 x 1).val = (x 1).val := by simp [after]
    have h2 : (after 2 x 2).val = ((x 2).val + 1) % n 2 := by
      simp [after, Fin.val_add, Nat.add_mod_mod]
    rw [h0, h1, h2, neg_one_pow_succ_mod_even_f22 (hEven 2) (x 2).isLt]; ring

private lemma checkerSign_before_f22 (hEven : ∀ a : Fin 3, Even (n a)) (a : Fin 3) (x : Sites n) :
    checkerSign (before a x) = -checkerSign x := by
  have h := checkerSign_after_f22 hEven a (before a x)
  rw [after_before] at h
  linarith

private lemma checkerField_after_f22 (hEven : ∀ a : Fin 3, Even (n a)) (a b : Fin 3) (x : Sites n) :
    checkerField (n := n) a (after b x) = -checkerField (n := n) a x := by
  unfold checkerField
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  · simp [checkerSign_after_f22 hEven b x]
  · simp [checkerSign_after_f22 hEven b x]
  · simp

private lemma checkerField_before_f22 (hEven : ∀ a : Fin 3, Even (n a)) (a b : Fin 3) (x : Sites n) :
    checkerField (n := n) a (before b x) = -checkerField (n := n) a x := by
  unfold checkerField
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  · simp [checkerSign_before_f22 hEven b x]
  · simp [checkerSign_before_f22 hEven b x]
  · simp

/-- **Mod szachownicowy `checkerField` jest dokładnym modem własnym operatora `ne₀⁻¹ · opticalCurlB np₀`:**
na dowolnym parzystym 3-torusie i w dowolnym jednorodnym ośrodku `ne₀, np₀ > 0` jego wartość własna
wynosi dokładnie `12 / (ne₀ * np₀)`. -/
theorem checkerField_eigenmode (hEven : ∀ a : Fin 3, Even (n a))
    {ne₀ np₀ : ℝ} (hne₀ : 0 < ne₀) (hnp₀ : 0 < np₀) (a : Fin 3) (x : Sites n) :
    ne₀⁻¹ * opticalCurlB (fun _ _ _ => np₀) (checkerField (n := n)) a x =
      (12 / (ne₀ * np₀)) * checkerField (n := n) a x := by
  have hflux (b : Fin 3) (y : Sites n) :
      flux (checkerField (n := n)) a b y =
        2 * (checkerField (n := n) a y - checkerField (n := n) b y) := by
    unfold flux
    rw [checkerField_after_f22 hEven b a y, checkerField_after_f22 hEven a b y]
    ring
  have hsum_zero : (∑ b : Fin 3, checkerField (n := n) b x) = 0 := by
    unfold checkerField
    simp [Fin.sum_univ_three]
  have hcurl :
      opticalCurlB (fun _ _ _ => np₀) (checkerField (n := n)) a x =
        (12 / np₀) * checkerField (n := n) a x := by
    unfold opticalCurlB
    have hterm (b : Fin 3) :
        flux (checkerField (n := n)) a b x / np₀ -
          flux (checkerField (n := n)) a b (before b x) / np₀ =
        (4 / np₀) * checkerField (n := n) a x - (4 / np₀) * checkerField (n := n) b x := by
      rw [hflux b x, hflux b (before b x),
          checkerField_before_f22 hEven a b x, checkerField_before_f22 hEven b b x]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, sub_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hcurl]
  field_simp [hne₀.ne', hnp₀.ne']

private lemma opticalCurlB_smul_f22 (np : PlaqWeight n) (c : ℝ) (A : LinkArray n)
    (a : Fin 3) (x : Sites n) :
    opticalCurlB np (fun b y => c * A b y) a x = c * opticalCurlB np A a x := by
  have hfl (b : Fin 3) (y : Sites n) :
      flux (fun d z => c * A d z) a b y = c * flux A a b y := by
    unfold flux; ring
  unfold opticalCurlB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hfl b x, hfl b (before b x)]
  ring

/-- **Pojedynczy krok `opticalYeeStep` na niestabilnym wektorze własnym powyżej progu CFL (`ω² dt² > 4`):**
dla dowolnego modu własnego `P` z wartością własną `ω2` taką, że `4 < ω2 * dt²`, istnieje `ρ > 1`
(`ρ = q + √(q² - 1)` dla `q = ω2 dt² / 2 - 1 > 1`) i `α = -dt ω2 / √(q² - 1)` takie, że krok
mnoży stan `(P, α • P)` dokładnie przez `-ρ`. -/
theorem opticalYeeStep_eigenmode_unstable_one_step (dt ω2 : ℝ)
    (ne : LinkArray n) (np : PlaqWeight n) (P : LinkArray n)
    (hEig : ∀ a x, (ne a x)⁻¹ * opticalCurlB np P a x = ω2 * P a x)
    (hOver : 4 < ω2 * dt ^ 2) :
    let q : ℝ := ω2 * dt ^ 2 / 2 - 1
    let ρ : ℝ := q + Real.sqrt (q ^ 2 - 1)
    let α : ℝ := -(dt * ω2) / Real.sqrt (q ^ 2 - 1)
    1 < ρ ∧
    opticalYeeStep dt ne np (P, fun a x => α * P a x) =
      (fun a x => (-ρ) * P a x, fun a x => (-ρ) * (α * P a x)) := by
  intro q ρ α
  have hq_gt : 1 < q := by dsimp only [q]; linarith
  have hq2_pos : 0 < q ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (q ^ 2 - 1) := Real.sqrt_pos.mpr hq2_pos
  have hs_sq : (Real.sqrt (q ^ 2 - 1)) ^ 2 = q ^ 2 - 1 := Real.sq_sqrt hq2_pos.le
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hωdt : ω2 * dt ^ 2 = 2 * (q + 1) := by dsimp only [q]; ring
  have hE_coeff : α + dt * ω2 * (1 - dt / 2 * α) = (-ρ) * α := by
    have h1 : α * Real.sqrt (q ^ 2 - 1) = -(dt * ω2) := div_mul_cancel₀ _ hs_pos.ne'
    have hmul : (α + dt * ω2 * (1 - dt / 2 * α)) * Real.sqrt (q ^ 2 - 1) =
        ((-ρ) * α) * Real.sqrt (q ^ 2 - 1) := by
      have hL : (α + dt * ω2 * (1 - dt / 2 * α)) * Real.sqrt (q ^ 2 - 1) =
          (1 - ω2 * dt ^ 2 / 2) * (α * Real.sqrt (q ^ 2 - 1)) + dt * ω2 * Real.sqrt (q ^ 2 - 1) := by ring
      have hR : ((-ρ) * α) * Real.sqrt (q ^ 2 - 1) = (-ρ) * (α * Real.sqrt (q ^ 2 - 1)) := by ring
      rw [hL, hR, h1]
      dsimp only [ρ, q]
      ring
    exact mul_right_cancel₀ hs_pos.ne' hmul
  have hA_coeff : (1 - dt / 2 * α) - dt / 2 * ((-ρ) * α) = -ρ := by
    have h1 : α * Real.sqrt (q ^ 2 - 1) = -(dt * ω2) := div_mul_cancel₀ _ hs_pos.ne'
    have hmul : ((1 - dt / 2 * α) - dt / 2 * ((-ρ) * α)) * Real.sqrt (q ^ 2 - 1) =
        (-ρ) * Real.sqrt (q ^ 2 - 1) := by
      have hL : ((1 - dt / 2 * α) - dt / 2 * ((-ρ) * α)) * Real.sqrt (q ^ 2 - 1) =
          Real.sqrt (q ^ 2 - 1) + (dt / 2) * (ρ - 1) * (α * Real.sqrt (q ^ 2 - 1)) := by ring
      rw [hL, h1]
      have hdt2 : (dt / 2) * (ρ - 1) * (-(dt * ω2)) = -((ω2 * dt ^ 2 / 2) * (ρ - 1)) := by ring
      rw [hdt2]
      dsimp only [ρ]
      linear_combination -(1 / 2 : ℝ) * (q + Real.sqrt (q ^ 2 - 1) - 1) * hωdt + hs_sq
    exact mul_right_cancel₀ hs_pos.ne' hmul
  have hAh : (fun a x => P a x - dt / 2 * (α * P a x)) =
      fun a x => (1 - dt / 2 * α) * P a x := by
    funext a x; ring
  have hE_eq :
      (fun a x => α * P a x + dt * ((ne a x)⁻¹ *
        opticalCurlB np (fun b y => P b y - dt / 2 * (α * P b y)) a x)) =
      fun a x => (-ρ) * (α * P a x) := by
    funext a x
    rw [hAh, opticalCurlB_smul_f22, mul_left_comm (ne a x)⁻¹, hEig a x]
    calc α * P a x + dt * ((1 - dt / 2 * α) * (ω2 * P a x))
        = (α + dt * ω2 * (1 - dt / 2 * α)) * P a x := by ring
      _ = ((-ρ) * α) * P a x := by rw [hE_coeff]
      _ = (-ρ) * (α * P a x) := by ring
  refine ⟨hρ_gt, ?_⟩
  apply Prod.ext
  · funext a x
    unfold opticalYeeStep
    dsimp only
    have hE' : α * P a x + dt * ((ne a x)⁻¹ *
        opticalCurlB np (fun b y => P b y - dt / 2 * (α * P b y)) a x) = (-ρ) * (α * P a x) :=
      congrFun (congrFun hE_eq a) x
    rw [hE']
    linear_combination (P a x) * hA_coeff
  · unfold opticalYeeStep
    exact hE_eq

/-- Liniowość pojedynczego kroku `opticalYeeStep` względem skalowania stanu `(A, E) ↦ (c • A, c • E)`. -/
private lemma opticalYeeStep_scale (dt c : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (A E : LinkArray n) :
    opticalYeeStep dt ne np (fun a x => c * A a x, fun a x => c * E a x) =
      (fun a x => c * (opticalYeeStep dt ne np (A, E)).1 a x,
       fun a x => c * (opticalYeeStep dt ne np (A, E)).2 a x) := by
  have hAh : (fun a x => c * A a x - dt / 2 * (c * E a x)) =
      fun a x => c * (A a x - dt / 2 * E a x) := by
    funext a x; ring
  have hE : (fun a x => c * E a x + dt * ((ne a x)⁻¹ *
      opticalCurlB np (fun b y => c * A b y - dt / 2 * (c * E b y)) a x)) =
      fun a x => c * (opticalYeeStep dt ne np (A, E)).2 a x := by
    funext a x
    rw [hAh, opticalCurlB_smul_f22]
    unfold opticalYeeStep; dsimp only; ring
  apply Prod.ext
  · funext a x
    unfold opticalYeeStep
    dsimp only
    have hE' := congrFun (congrFun hE a) x
    unfold opticalYeeStep at hE'
    dsimp only at hE'
    rw [hE']
    ring
  · exact hE

/-- **Wielokrotna iteracja `opticalYeeStep^[k]` na niestabilnym wektorze własnym:**
po `k` krokach stan rośnie wykładniczo dokładnie jak `(-ρ)^k` (`ρ > 1`). -/
theorem opticalYeeStep_eigenmode_unstable_iter (dt ω2 : ℝ)
    (ne : LinkArray n) (np : PlaqWeight n) (P : LinkArray n)
    (hEig : ∀ a x, (ne a x)⁻¹ * opticalCurlB np P a x = ω2 * P a x)
    (hOver : 4 < ω2 * dt ^ 2) (k : ℕ) :
    let q : ℝ := ω2 * dt ^ 2 / 2 - 1
    let ρ : ℝ := q + Real.sqrt (q ^ 2 - 1)
    let α : ℝ := -(dt * ω2) / Real.sqrt (q ^ 2 - 1)
    (opticalYeeStep dt ne np)^[k] (P, fun a x => α * P a x) =
      (fun a x => (-ρ) ^ k * P a x, fun a x => (-ρ) ^ k * (α * P a x)) := by
  intro q ρ α
  have hstep : opticalYeeStep dt ne np (P, fun a x => α * P a x) =
      (fun a x => (-ρ) * P a x, fun a x => (-ρ) * (α * P a x)) :=
    (opticalYeeStep_eigenmode_unstable_one_step dt ω2 ne np P hEig hOver).2
  induction k with
  | zero =>
    apply Prod.ext <;> funext a x <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, opticalYeeStep_scale, hstep]
    apply Prod.ext <;> funext a x <;> simp [pow_succ] <;> ring

/-- Jednorodność kwadratowa energii `opticalEnergy` względem skalowania pól `(A, E) ↦ (c • A, c • E)`. -/
theorem opticalEnergy_scale (c : ℝ) (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n) :
    opticalEnergy ne np (fun a x => c * A a x) (fun a x => c * E a x) =
      c ^ 2 * opticalEnergy ne np A E := by
  have hfl (a b : Fin 3) (x : Sites n) :
      flux (fun d y => c * A d y) a b x = c * flux A a b x := by
    unfold flux; ring
  unfold opticalEnergy
  have h1 : (∑ a : Fin 3, ∑ x : Sites n, ne a x * (c * E a x) ^ 2) =
      c ^ 2 * ∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2 := by
    have hpt (a : Fin 3) (x : Sites n) : ne a x * (c * E a x) ^ 2 = c ^ 2 * (ne a x * (E a x) ^ 2) := by ring
    simp_rw [hpt, ← Finset.mul_sum]
  have h2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux (fun d y => c * A d y) a b x) ^ 2 / np a b x) =
      c ^ 2 * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A a b x) ^ 2 / np a b x := by
    have hpt (a b : Fin 3) (x : Sites n) :
        (flux (fun d y => c * A d y) a b x) ^ 2 / np a b x = c ^ 2 * ((flux A a b x) ^ 2 / np a b x) := by
      rw [hfl a b x]; ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [h1, h2]
  ring

/-- **Formalna niestabilność wykładnicza `opticalYeeStep` powyżej ostrego progu CFL (`3 dt² > ne₀ * np₀`):**
na dowolnym parzystym 3-torusie i w dowolnym jednorodnym ośrodku `ne₀, np₀ > 0`, jeśli `ne₀ * np₀ < 3 * dt²`,
to istnieje stan początkowy `s₀` o ściśle dodatniej energii, którego energia po `k` krokach rośnie do `+∞`
wykładniczo (zamyka ostrość progu stabilności CFL z obu stron!). -/
theorem opticalYeeStep_cfl_unstable_even (hEven : ∀ a : Fin 3, Even (n a))
    (dt : ℝ) {ne₀ np₀ : ℝ} (hne₀ : 0 < ne₀) (hnp₀ : 0 < np₀)
    (hOverCFL : ne₀ * np₀ < 3 * dt ^ 2) :
    ∃ s₀ : LinkArray n × LinkArray n,
      0 < opticalEnergy (fun _ _ => ne₀) (fun _ _ _ => np₀) s₀.1 s₀.2 ∧
      Tendsto (fun k : ℕ =>
        let sk := (opticalYeeStep dt (fun _ _ => ne₀) (fun _ _ _ => np₀))^[k] s₀
        opticalEnergy (fun _ _ => ne₀) (fun _ _ _ => np₀) sk.1 sk.2) atTop atTop := by
  let ω2 : ℝ := 12 / (ne₀ * np₀)
  have hOver : 4 < ω2 * dt ^ 2 := by
    dsimp only [ω2]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hne₀ hnp₀)]
    linarith
  let q : ℝ := ω2 * dt ^ 2 / 2 - 1
  let ρ : ℝ := q + Real.sqrt (q ^ 2 - 1)
  let α : ℝ := -(dt * ω2) / Real.sqrt (q ^ 2 - 1)
  let s₀ : LinkArray n × LinkArray n := (checkerField (n := n), fun a x => α * checkerField (n := n) a x)
  have hEig := checkerField_eigenmode hEven hne₀ hnp₀
  have hρ_gt : 1 < ρ :=
    (opticalYeeStep_eigenmode_unstable_one_step dt ω2
      (fun _ _ => ne₀) (fun _ _ _ => np₀) (checkerField (n := n)) hEig hOver).1
  have hE0_pos : 0 < opticalEnergy (fun _ _ => ne₀) (fun _ _ _ => np₀) s₀.1 s₀.2 := by
    obtain ⟨h12, hsum_pos⟩ := checkerField_flux_sq_eq_twelve_mul hEven
    have hE_nn : 0 ≤ ∑ a : Fin 3, ∑ x : Sites n, ne₀ * (s₀.2 a x) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => mul_nonneg hne₀.le (sq_nonneg _)
    have hB_pos : 0 < ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux s₀.1 a b x) ^ 2 / np₀ := by
      have hdiv : (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux (checkerField (n := n)) a b x) ^ 2 / np₀) =
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux (checkerField (n := n)) a b x) ^ 2) / np₀ := by
        simp only [Finset.sum_div]
      change 0 < ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux (checkerField (n := n)) a b x) ^ 2 / np₀
      rw [hdiv]
      exact div_pos (by linarith) hnp₀
    unfold opticalEnergy
    linarith
  refine ⟨s₀, hE0_pos, ?_⟩
  have hseq :
      (fun k : ℕ =>
        let sk := (opticalYeeStep dt (fun _ _ => ne₀) (fun _ _ _ => np₀))^[k] s₀
        opticalEnergy (fun _ _ => ne₀) (fun _ _ _ => np₀) sk.1 sk.2) =
      fun k : ℕ => (ρ ^ 2) ^ k * opticalEnergy (fun _ _ => ne₀) (fun _ _ _ => np₀) s₀.1 s₀.2 := by
    funext k
    dsimp only
    rw [opticalYeeStep_eigenmode_unstable_iter dt ω2 (fun _ _ => ne₀) (fun _ _ _ => np₀)
          (checkerField (n := n)) hEig hOver k,
        opticalEnergy_scale]
    have hpow : ((-ρ) ^ k) ^ 2 = (ρ ^ 2) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq]
    rw [hpow]
  rw [hseq]
  have hρ2_gt : 1 < ρ ^ 2 := by nlinarith
  exact (tendsto_pow_atTop_atTop_of_one_lt hρ2_gt).atTop_mul_const hE0_pos

end CFLInstability

/-! ### 2. Nieparzystość `ln(opticalIndex 1 Φ)` i podstawienie `opticalIndex` do nieliniowej zasady Fermata (§5.5b, §6) -/

/-- **Dokładna nieparzystość `ln(opticalIndex 1 Φ)` w OTW (`γ = 1`) — formalizacja uwagi §6 raportu 75 i §10 raportu 67:**
dla `-(1/2) < Φ < 1/2` zachodzi dokładnie `log (opticalIndex 1 (-Φ)) = -log (opticalIndex 1 Φ)`. -/
theorem log_opticalIndex_gr_odd {Φ : ℝ} (hlo : -(1 / 2 : ℝ) < Φ) (hhi : Φ < 1 / 2) :
    Real.log (opticalIndex 1 (-Φ)) = -Real.log (opticalIndex 1 Φ) := by
  have hp1 : 0 < 1 + 2 * Φ := by linarith
  have hp2 : 0 < 1 - 2 * Φ := by linarith
  have hprod : opticalIndex 1 (-Φ) * opticalIndex 1 Φ = 1 := by
    unfold opticalIndex
    have ha : (1 - 2 * (1 : ℝ) * (-Φ)) / (1 + 2 * (-Φ)) = (1 + 2 * Φ) / (1 - 2 * Φ) := by ring
    have hb : (1 - 2 * (1 : ℝ) * Φ) / (1 + 2 * Φ) = (1 - 2 * Φ) / (1 + 2 * Φ) := by ring
    rw [ha, hb, ← Real.sqrt_mul (div_nonneg hp1.le hp2.le)]
    have h1 : ((1 + 2 * Φ) / (1 - 2 * Φ)) * ((1 - 2 * Φ) / (1 + 2 * Φ)) = 1 := by
      field_simp [hp1.ne', hp2.ne']
    rw [h1, Real.sqrt_one]
  have hpos1 : 0 < opticalIndex 1 (-Φ) := by
    unfold opticalIndex
    have ha : (1 - 2 * (1 : ℝ) * (-Φ)) / (1 + 2 * (-Φ)) = (1 + 2 * Φ) / (1 - 2 * Φ) := by ring
    rw [ha]; exact Real.sqrt_pos.mpr (div_pos hp1 hp2)
  have hpos2 : 0 < opticalIndex 1 Φ := by
    unfold opticalIndex
    have hb : (1 - 2 * (1 : ℝ) * Φ) / (1 + 2 * Φ) = (1 - 2 * Φ) / (1 + 2 * Φ) := by ring
    rw [hb]; exact Real.sqrt_pos.mpr (div_pos hp2 hp1)
  have hlog := congrArg Real.log hprod
  rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_one] at hlog
  linarith

/-- Ścisła pochodna radialna współczynnika załamania `n(r) = opticalIndex γ (-GM / r)` dla `r > 0`. -/
def opticalIndexRadialDeriv (γ GM r : ℝ) : ℝ :=
  -(1 + γ) * GM / (r ^ 2 * (1 - 2 * GM / r) ^ 2 * opticalIndex γ (-GM / r))

/-- **Twierdzenie o pochodnej radialnej `opticalIndex γ (-GM / r)`:**
dla `0 < r`, `0 < 1 - 2 GM / r` i `0 < 1 + 2 γ GM / r` funkcja `r ↦ opticalIndex γ (-GM / r)`
ma pochodną równą dokładnie `opticalIndexRadialDeriv γ GM r`. -/
theorem opticalIndex_radial_hasDerivAt (γ GM : ℝ) {r : ℝ}
    (hr : 0 < r) (hden : 0 < 1 - 2 * GM / r) (hnum : 0 < 1 + 2 * γ * GM / r) :
    HasDerivAt (fun ρ : ℝ => opticalIndex γ (-GM / ρ)) (opticalIndexRadialDeriv γ GM r) r := by
  have hden' : 0 < 1 + 2 * (-GM / r) := by
    have : 1 + 2 * (-GM / r) = 1 - 2 * GM / r := by ring
    linarith
  have hnum' : 0 < 1 - 2 * γ * (-GM / r) := by
    have : 1 - 2 * γ * (-GM / r) = 1 + 2 * γ * GM / r := by ring
    linarith
  have hPhi : HasDerivAt (fun ρ : ℝ => -GM / ρ) (GM / r ^ 2) r := by
    have h1 := (hasDerivAt_const r (-GM)).div (hasDerivAt_id r) hr.ne'
    refine h1.congr_deriv ?_
    simp only [id_eq]
    ring
  have hcomp := (opticalIndex_hasDerivAt γ hden' hnum').comp r hPhi
  refine hcomp.congr_deriv ?_
  unfold opticalIndexRadialDeriv
  have h1 : 1 + 2 * (-GM / r) = 1 - 2 * GM / r := by ring
  rw [h1, div_mul_div_comm]
  congr 1
  ring

/-- **Dokładna nieliniowa krzywizna promienia Fermata w metryce optycznej `opticalIndex γ (-GM / r)`:**
podstawia `n(r) = opticalIndex γ (-GM / r)` do `fermat_ray_exact_curvature` bez przybliżenia Borna. -/
theorem fermat_ray_opticalIndex_curvature (γ GM : ℝ) {x y vx vy : ℝ → ℝ}
    (hRay : IsFermatSphericalRay (fun ρ => opticalIndex γ (-GM / ρ))
      (opticalIndexRadialDeriv γ GM) x y vx vy)
    {s dn ax ay : ℝ}
    (hdn : HasDerivAt (fun t => opticalIndex γ (-GM / Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) dn s)
    (hax : HasDerivAt vx ax s) (hay : HasDerivAt vy ay s) :
    let r : ℝ := Real.sqrt ((x s) ^ 2 + (y s) ^ 2)
    vx s * ay - vy s * ax =
      ((1 + γ) * GM / (r ^ 3 * (1 - 2 * GM / r) ^ 2 * (opticalIndex γ (-GM / r)) ^ 3)) *
        opticalAngularMomentum (fun ρ => opticalIndex γ (-GM / ρ)) x y vx vy s := by
  intro r
  have hcurv := fermat_ray_exact_curvature hRay hdn hax hay
  change vx s * ay - vy s * ax =
    -(opticalIndexRadialDeriv γ GM r / ((opticalIndex γ (-GM / r)) ^ 2 * r)) *
      opticalAngularMomentum (fun ρ => opticalIndex γ (-GM / ρ)) x y vx vy s at hcurv
  rw [hcurv]
  congr 1
  unfold opticalIndexRadialDeriv
  rw [div_div, ← neg_div]
  congr 1 <;> ring

/-- **Ścisłe przyciąganie promienia ku masie w pełnej nieliniowej optyce Fermata:**
dla `-1 < γ` (w szczególności dla OTW `γ = 1` i Soldnera `γ = 0`), `0 < GM`, na zewnątrz horyzontu
`0 < 1 - 2 GM / r` i `0 < 1 + 2 γ GM / r`, jeśli promień mija masę górą (`L_opt < 0`), to jego
nieliniowa krzywizna `vx ay - vy ax` jest ściśle ujemna (zakrzywia się ku masie w każdym punkcie toru!). -/
theorem fermat_ray_opticalIndex_bends_toward_mass {γ GM : ℝ}
    (hγ : -1 < γ) (hGM : 0 < GM) {x y vx vy : ℝ → ℝ}
    (hRay : IsFermatSphericalRay (fun ρ => opticalIndex γ (-GM / ρ))
      (opticalIndexRadialDeriv γ GM) x y vx vy)
    {s dn ax ay : ℝ}
    (hdn : HasDerivAt (fun t => opticalIndex γ (-GM / Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) dn s)
    (hax : HasDerivAt vx ax s) (hay : HasDerivAt vy ay s)
    (hden : 0 < 1 - 2 * GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2))
    (hnum : 0 < 1 + 2 * γ * GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2))
    (hLneg : opticalAngularMomentum (fun ρ => opticalIndex γ (-GM / ρ)) x y vx vy s < 0) :
    vx s * ay - vy s * ax < 0 := by
  rw [fermat_ray_opticalIndex_curvature γ GM hRay hdn hax hay]
  obtain ⟨hrpos, _, _, _, _, _⟩ := hRay s
  have hidx_pos : 0 < opticalIndex γ (-GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2)) := by
    unfold opticalIndex
    have h1 : 1 - 2 * γ * (-GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2)) =
        1 + 2 * γ * GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2) := by ring
    have h2 : 1 + 2 * (-GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2)) =
        1 - 2 * GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2) := by ring
    rw [h1, h2]
    exact Real.sqrt_pos.mpr (div_pos hnum hden)
  have h1g : 0 < 1 + γ := by linarith
  have hfac_pos :
      0 < (1 + γ) * GM /
        ((Real.sqrt ((x s) ^ 2 + (y s) ^ 2)) ^ 3 *
          (1 - 2 * GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2)) ^ 2 *
          (opticalIndex γ (-GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2))) ^ 3) := by
    positivity
  exact mul_neg_of_pos_of_neg hfac_pos hLneg

/-- **Nieliniowy falsyfikator Nordströma (`γ = -1`) w pełnej zasadzie Fermata:**
dla każdego nieliniowego promienia Fermata w teorii Nordströma na zewnątrz `1 - 2 GM / r > 0`
prędkość `(vx, vy)` jest ściśle stała, a tor jest dokładnie linią prostą `(x 0 + vx 0 * s, y 0 + vy 0 * s)`. -/
theorem fermat_ray_nordstrom_straight (GM : ℝ) {x y vx vy : ℝ → ℝ}
    (hRay : IsFermatSphericalRay (fun ρ => opticalIndex (-1) (-GM / ρ))
      (opticalIndexRadialDeriv (-1) GM) x y vx vy)
    (hOut : ∀ s : ℝ, 0 < 1 - 2 * GM / Real.sqrt ((x s) ^ 2 + (y s) ^ 2)) (s : ℝ) :
    vx s = vx 0 ∧ vy s = vy 0 ∧
    x s = x 0 + vx 0 * s ∧ y s = y 0 + vy 0 * s := by
  have hn1 (t : ℝ) : opticalIndex (-1) (-GM / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) = 1 := by
    apply SeedCore.L5_DiscreteOpticalInvariants.opticalIndex_nordstrom_eq_one
    have h := hOut t
    have heq : 1 + 2 * (-GM / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) =
        1 - 2 * GM / Real.sqrt ((x t) ^ 2 + (y t) ^ 2) := by ring
    linarith
  have hnp0 (r : ℝ) : opticalIndexRadialDeriv (-1) GM r = 0 := by
    unfold opticalIndexRadialDeriv; ring
  have hvx_rate (t : ℝ) : HasDerivAt vx 0 t := by
    obtain ⟨_, _, _, _, hpx, _⟩ := hRay t
    have hEq : (fun u => opticalIndex (-1) (-GM / Real.sqrt ((x u) ^ 2 + (y u) ^ 2)) * vx u) = vx := by
      funext u; rw [hn1 u, one_mul]
    rw [hEq, hnp0] at hpx
    simpa using hpx
  have hvy_rate (t : ℝ) : HasDerivAt vy 0 t := by
    obtain ⟨_, _, _, _, _, hpy⟩ := hRay t
    have hEq : (fun u => opticalIndex (-1) (-GM / Real.sqrt ((x u) ^ 2 + (y u) ^ 2)) * vy u) = vy := by
      funext u; rw [hn1 u, one_mul]
    rw [hEq, hnp0] at hpy
    simpa using hpy
  have hvx_const (t : ℝ) : vx t = vx 0 :=
    is_const_of_deriv_eq_zero (fun u => (hvx_rate u).differentiableAt) (fun u => (hvx_rate u).deriv) t 0
  have hvy_const (t : ℝ) : vy t = vy 0 :=
    is_const_of_deriv_eq_zero (fun u => (hvy_rate u).differentiableAt) (fun u => (hvy_rate u).deriv) t 0
  have hx_lin : x s - vx 0 * s = x 0 - vx 0 * 0 := by
    have hrate (t : ℝ) : HasDerivAt (fun u => x u - vx 0 * u) 0 t := by
      obtain ⟨_, _, hx, _, _, _⟩ := hRay t
      rw [hvx_const t] at hx
      have hd := hx.sub ((hasDerivAt_id t).const_mul (vx 0))
      refine hd.congr_deriv ?_; ring
    exact is_const_of_deriv_eq_zero (fun u => (hrate u).differentiableAt) (fun u => (hrate u).deriv) s 0
  have hy_lin : y s - vy 0 * s = y 0 - vy 0 * 0 := by
    have hrate (t : ℝ) : HasDerivAt (fun u => y u - vy 0 * u) 0 t := by
      obtain ⟨_, _, _, hy, _, _⟩ := hRay t
      rw [hvy_const t] at hy
      have hd := hy.sub ((hasDerivAt_id t).const_mul (vy 0))
      refine hd.congr_deriv ?_; ring
    exact is_const_of_deriv_eq_zero (fun u => (hrate u).differentiableAt) (fun u => (hrate u).deriv) s 0
  exact ⟨hvx_const s, hvy_const s, by linarith, by linarith⟩

#print axioms checkerField_eigenmode
#print axioms opticalYeeStep_eigenmode_unstable_one_step
#print axioms opticalYeeStep_eigenmode_unstable_iter
#print axioms opticalEnergy_scale
#print axioms opticalYeeStep_cfl_unstable_even
#print axioms log_opticalIndex_gr_odd
#print axioms opticalIndex_radial_hasDerivAt
#print axioms fermat_ray_opticalIndex_curvature
#print axioms fermat_ray_opticalIndex_bends_toward_mass
#print axioms fermat_ray_nordstrom_straight

end SeedCore.L5_CFLInstabilityAndNonlinearFermat

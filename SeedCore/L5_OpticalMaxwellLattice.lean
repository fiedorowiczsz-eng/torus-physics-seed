import SeedCore.L4_DiracMaxwellBridge
import SeedCore.L5_DiracMaxwellPhysics
import SeedCore.L5_SUNConfinementAndOpticalMetric

/-!
# SeedCore.L5_OpticalMaxwellLattice — Równania Maxwella–Yee Plebańskiego w niejednorodnym ośrodku optycznym `n(x)` na 3-torusie `Sites n`

Fala 18, Moduł 2 — buduje formalną bazę **1-do-1 pod Etap 4B (Kryterium 27: propagacja pakietu falowego EM
na tej samej 3D kracie Maxwella–Yee w metryce optycznej `n_opt(γ, Φ)`)**:

W izotropowej metryce grawitacyjnej `ds² = -(1 + 2 Φ) dt² + (1 - 2 γ Φ) dx²` równania Maxwella
w zakrzywionej czasoprzestrzeni są ściśle równoważne równaniom Plebańskiego w płaskiej przestrzeni 3D
z przenikalnością `ε(x) = μ(x) = n_opt(x) > 0` (`D = n E`, `B = n H`, efektywna prędkość `c_eff = 1 / n_opt`).

1. **Ważony operator rotacji `opticalCurlB` i całka przez części na `Sites n`:**
   - `opticalCurlB np A a x := ∑ b : Fin 3, (flux A a b x / np a b x - flux A a b (before b x) / np a b (before b x))`.
   - `opticalCurlB_vacuum`: dla `np ≡ 1` redukuje się dokładnie do `magnetic A` (operator rotacji z `DiracMaxwellDynamics`).
   - `divergence_opticalCurlB_zero`: dla symetrycznych wag `np a b x = np b a x` dywergencja `opticalCurlB` znika tożsamościowo.
   - `optical_ibp`: dyskretne całkowanie przez części `(1/2) ∑ (flux A)(flux F)/np = ∑ F · opticalCurlB np A`.
2. **Ciągła dynamika Plebańskiego `OpticalMaxwellDynamics ne np A E`:**
   - `opticalEnergy_nonneg`: energia `H = (1/2) ∑ ne E² + (1/4) ∑ (flux A)² / np ≥ 0`.
   - `opticalMaxwell_energy_conserved`: ścisłe zachowanie energii `H(t) = H(0)` dla dowolnego niejednorodnego ośrodka `ne, np > 0`.
   - `opticalMaxwell_gauss_conserved`: ścisłe zachowanie prawa Gaussa `div (ne · E) = const`.
3. **Symplektyczny krok dyskretny `opticalYeeStep dt ne np (A, E)` (1-do-1 dla symulatora 4B):**
   - `opticalYeeStep_gauss_exact`: dokładne algebraiczne zachowanie `div (ne · E)` przy dowolnym kroku `dt`.
   - `opticalYeeStep_time_reversible`: ścisła odwracalność w czasie `opticalYeeStep (-dt) (opticalYeeStep dt s) = s`.
4. **Ścisła fala poprzeczna w jednorodnym ośrodku `n₀ = opticalIndex γ Φ` (`optical_wave_witness`):**
   - W jednorodnym ośrodku `ne ≡ n₀`, `np ≡ n₀` (`n₀ > 0`) fala płaska ma dokładną dyspersję
     `ω_opt = (1 / n₀) * waveOmega0 n m = opticalSpeed γ Φ * waveOmega0 n m` (opóźnienie fazowe i grupowe Shapiro!).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_OpticalMaxwellLattice

open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SUNConfinementAndOpticalMetric
open scoped BigOperators

section OpticalLattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Pole wag plakietkowych (współczynnik załamania `n_p(a, b, x) > 0` na plakietce `(a, b)` w węźle `x`). -/
abbrev PlaqWeight (n : Fin 3 → ℕ) : Type := Fin 3 → Fin 3 → Sites n → ℝ

/-- Ważony operator rotacji magnetycznej Plebańskiego:
`(opticalCurlB np A)_a(x) = ∑_b [flux A a b x / np a b x - flux A a b (before b x) / np a b (before b x)]`. -/
def opticalCurlB (np : PlaqWeight n) (A : LinkArray n) : LinkArray n :=
  fun a x => ∑ b : Fin 3, (flux A a b x / np a b x - flux A a b (before b x) / np a b (before b x))

/-- Dla próżni `np ≡ 1` operator `opticalCurlB` redukuje się dokładnie do `magnetic` (operator rotacji z `DiracMaxwellDynamics`). -/
theorem opticalCurlB_vacuum (A : LinkArray n) :
    opticalCurlB (fun _ _ _ => (1 : ℝ)) A = magnetic A := by
  funext a x
  unfold opticalCurlB magnetic coDiv diff
  simp

/-- Energia pola EM w niejednorodnym ośrodku optycznym Plebańskiego (`ε = ne`, `μ = np`):
`H(A, E) = (1/2) ∑_{a,x} ne(a,x) E_a(x)² + (1/4) ∑_{a,b,x} (flux A a b x)² / np(a,b,x)`. -/
def opticalEnergy (ne : LinkArray n) (np : PlaqWeight n) (A E : LinkArray n) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2) +
  (1 / 4 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A a b x) ^ 2 / np a b x)

/-- Prawo Gaussa w niejednorodnym ośrodku optycznym: `div (ne · E) = 0`. -/
def opticalGauss (ne E : LinkArray n) : ScalarField n :=
  divergence (fun a x => ne a x * E a x)

/-- Ciągła dynamika Maxwella–Plebańskiego w statycznym ośrodku optycznym `(ne, np)` na `Sites n`. -/
def OpticalMaxwellDynamics (ne : LinkArray n) (np : PlaqWeight n)
    (A E : ℝ → LinkArray n) : Prop :=
  (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
  (∀ t a x, HasDerivAt (fun s => E s a x) ((ne a x)⁻¹ * opticalCurlB np (A t) a x) t)

/-- **Dywergencja ważonej rotacji magnetycznej znika tożsamościowo (`div (opticalCurlB np A) = 0`):**
zachodzi dla dowolnych symetrycznych wag plakietkowych `np a b x = np b a x` i dowolnego `A`. -/
theorem divergence_opticalCurlB_zero (np : PlaqWeight n)
    (hSymm : ∀ a b x, np a b x = np b a x) (A : LinkArray n) (x : Sites n) :
    divergence (opticalCurlB np A) x = 0 := by
  let G : Fin 3 → Fin 3 → Sites n → ℝ := fun a b y => flux A a b y / np a b y
  have hAnti (a b : Fin 3) (y : Sites n) : G a b y = -G b a y := by
    dsimp only [G]
    have hfa : flux A a b y = -flux A b a y := by unfold flux; ring
    rw [hfa, hSymm a b y, neg_div]
  have hdiv :
      divergence (opticalCurlB np A) x =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (G a b x - G a b (before b x) - G a b (before a x) + G a b (before b (before a x))) := by
    unfold divergence diff opticalCurlB
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [G]
    ring
  have hT :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (G a b x - G a b (before b x) - G a b (before a x) + G a b (before b (before a x)))) =
      -(∑ a : Fin 3, ∑ b : Fin 3,
        (G a b x - G a b (before b x) - G a b (before a x) + G a b (before b (before a x)))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hAnti b a x, hAnti b a (before a x), hAnti b a (before b x),
        hAnti b a (before a (before b x)), before_comm a b x]
    ring
  rw [hdiv]
  linarith

/-- **Dyskretne całkowanie przez części dla ważonej formy magnetycznej na 3-torusie `Sites n`:**
`(1/2) ∑_{a,b,x} flux A a b x · flux F a b x / np a b x = ∑_{a,x} F a x · opticalCurlB np A a x`. -/
theorem optical_ibp (np : PlaqWeight n) (hSymm : ∀ a b x, np a b x = np b a x)
    (A F : LinkArray n) :
    (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
        flux A a b x * flux F a b x / np a b x) =
      ∑ a : Fin 3, ∑ x : Sites n, F a x * opticalCurlB np A a x := by
  let G : Fin 3 → Fin 3 → Sites n → ℝ := fun a b y => flux A a b y / np a b y
  have hAnti (a b : Fin 3) (y : Sites n) : G a b y = -G b a y := by
    dsimp only [G]
    have hfa : flux A a b y = -flux A b a y := by unfold flux; ring
    rw [hfa, hSymm a b y, neg_div]
  have hpair (a b : Fin 3) :
      (∑ x : Sites n, G a b x * (F a x - F a (after b x))) =
      ∑ x : Sites n, F a x * (G a b x - G a b (before b x)) := by
    have hshift : (∑ x : Sites n, G a b x * F a (after b x)) =
        ∑ x : Sites n, G a b (before b x) * F a x := by
      rw [← Equiv.sum_comp (translation (n := n) b).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change G a b (before b x) * F a (after b (before b x)) = _
      rw [after_before]
    simp only [mul_sub, Finset.sum_sub_distrib, hshift]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hS1 :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, G a b x * (F a x - F a (after b x))) =
      ∑ a : Fin 3, ∑ x : Sites n, F a x * opticalCurlB np A a x := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [hpair a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold opticalCurlB
    rw [Finset.mul_sum]
  have hS2 :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, G a b x * (F b (after a x) - F b x)) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, G a b x * (F a x - F a (after b x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun x _ => ?_
    rw [hAnti b a x]
    ring
  have hflux_split :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, flux A a b x * flux F a b x / np a b x) =
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, G a b x * (F a x - F a (after b x))) +
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, G a b x * (F b (after a x) - F b x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [G]
    unfold flux
    ring
  rw [hflux_split, hS2, hS1]
  ring

theorem opticalEnergy_nonneg {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, 0 ≤ ne a x) (hnp : ∀ a b x, 0 ≤ np a b x) (A E : LinkArray n) :
    0 ≤ opticalEnergy ne np A E := by
  unfold opticalEnergy
  have h1 : 0 ≤ ∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (hne a x) (sq_nonneg _)
  have h2 : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A a b x) ^ 2 / np a b x :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      div_nonneg (sq_nonneg _) (hnp a b x)
  linarith

/-- **Ścisłe zachowanie energii w niejednorodnym ośrodku optycznym Plebańskiego.** -/
theorem opticalMaxwell_energy_conserved {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hSymm : ∀ a b x, np a b x = np b a x)
    {A E : ℝ → LinkArray n} (hDyn : OpticalMaxwellDynamics ne np A E) (t : ℝ) :
    opticalEnergy ne np (A t) (E t) = opticalEnergy ne np (A 0) (E 0) := by
  have hrate (s : ℝ) : HasDerivAt (fun τ => opticalEnergy ne np (A τ) (E τ)) 0 s := by
    have hEterm (a : Fin 3) (x : Sites n) :
        HasDerivAt (fun τ => ne a x * (E τ a x) ^ 2)
          (2 * (E s a x * opticalCurlB np (A s) a x)) s := by
      have hd := ((hDyn.2 s a x).pow 2).const_mul (ne a x)
      refine hd.congr_deriv ?_
      have hne' := hne a x
      field_simp [hne']
      ring
    have hBterm (a b : Fin 3) (x : Sites n) :
        HasDerivAt (fun τ => (flux (A τ) a b x) ^ 2 / np a b x)
          (-(2 * (flux (A s) a b x * flux (E s) a b x / np a b x))) s := by
      have hfl : HasDerivAt (fun τ => flux (A τ) a b x) (-flux (E s) a b x) s := by
        unfold flux
        have d1 := (((hDyn.1 s a x).add (hDyn.1 s b (after a x))).sub
          (hDyn.1 s a (after b x))).sub (hDyn.1 s b x)
        refine d1.congr_deriv ?_
        ring
      have hd := (hfl.pow 2).div_const (np a b x)
      refine hd.congr_deriv ?_
      ring
    have dE := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hEterm a x).const_mul (1 / 2 : ℝ)
    have dB := (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hBterm a b x).const_mul (1 / 4 : ℝ)
    refine (dE.add dB).congr_deriv ?_
    have hibp := optical_ibp np hSymm (A s) (E s)
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
    linarith
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) t 0

/-- **Ścisłe zachowanie prawa Gaussa `div (ne · E)` w niejednorodnym ośrodku optycznym.** -/
theorem opticalMaxwell_gauss_conserved {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hSymm : ∀ a b x, np a b x = np b a x)
    {A E : ℝ → LinkArray n} (hDyn : OpticalMaxwellDynamics ne np A E) (t : ℝ) (x : Sites n) :
    opticalGauss ne (E t) x = opticalGauss ne (E 0) x := by
  have hrate (s : ℝ) : HasDerivAt (fun τ => opticalGauss ne (E τ) x) 0 s := by
    have hD (a : Fin 3) (y : Sites n) :
        HasDerivAt (fun τ => ne a y * E τ a y) (opticalCurlB np (A s) a y) s := by
      have hd := (hDyn.2 s a y).const_mul (ne a y)
      refine hd.congr_deriv ?_
      exact mul_inv_cancel_left₀ (hne a y) _
    unfold opticalGauss divergence
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      (hD a x).sub (hD a (before a x))).congr_deriv ?_
    exact divergence_opticalCurlB_zero np hSymm (A s) x
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) t 0

/-! ### 2. Symplektyczny krok dyskretny `opticalYeeStep` (1-do-1 pod symulator 4B) -/

/-- Odwracalny w czasie krok Stranga–Yee dla równań Maxwella–Plebańskiego w ośrodku `(ne, np)`:
`A_{1/2} = A - (dt/2) E`, `E' = E + dt · ne⁻¹ · opticalCurlB np A_{1/2}`, `A' = A_{1/2} - (dt/2) E'`. -/
def opticalYeeStep (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (s : LinkArray n × LinkArray n) : LinkArray n × LinkArray n :=
  let A_half : LinkArray n := fun a x => s.1 a x - (dt / 2) * s.2 a x
  let E_new : LinkArray n := fun a x => s.2 a x + dt * ((ne a x)⁻¹ * opticalCurlB np A_half a x)
  let A_new : LinkArray n := fun a x => A_half a x - (dt / 2) * E_new a x
  (A_new, E_new)

/-- **Dokładne algebraiczne zachowanie prawa Gaussa `div (ne · E)` przez krok dyskretny `opticalYeeStep`:**
zachodzi dla dowolnego kroku czasowego `dt : ℝ` i dowolnego niejednorodnego ośrodka `(ne, np)`. -/
theorem opticalYeeStep_gauss_exact (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hSymm : ∀ a b x, np a b x = np b a x)
    (s : LinkArray n × LinkArray n) (x : Sites n) :
    opticalGauss ne (opticalYeeStep dt ne np s).2 x = opticalGauss ne s.2 x := by
  let A_half : LinkArray n := fun a y => s.1 a y - (dt / 2) * s.2 a y
  have hD (a : Fin 3) (y : Sites n) :
      ne a y * (opticalYeeStep dt ne np s).2 a y =
        ne a y * s.2 a y + dt * opticalCurlB np A_half a y := by
    unfold opticalYeeStep
    dsimp only [A_half]
    rw [mul_add, ← mul_assoc, mul_comm (ne a y) dt, mul_assoc, mul_inv_cancel_left₀ (hne a y)]
  have hdiv0 := divergence_opticalCurlB_zero np hSymm A_half x
  unfold opticalGauss divergence diff at hdiv0 ⊢
  simp_rw [hD]
  have hsplit :
      (∑ a : Fin 3, ((ne a x * s.2 a x + dt * opticalCurlB np A_half a x) -
          (ne a (before a x) * s.2 a (before a x) + dt * opticalCurlB np A_half a (before a x)))) =
      (∑ a : Fin 3, (ne a x * s.2 a x - ne a (before a x) * s.2 a (before a x))) +
        dt * (∑ a : Fin 3, (opticalCurlB np A_half a x - opticalCurlB np A_half a (before a x))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit, hdiv0, mul_zero, add_zero]

/-- **Ścisła odwracalność w czasie kroku dyskretnego `opticalYeeStep`:**
`opticalYeeStep (-dt) ne np (opticalYeeStep dt ne np s) = s`. -/
theorem opticalYeeStep_time_reversible (dt : ℝ) (ne : LinkArray n) (np : PlaqWeight n)
    (s : LinkArray n × LinkArray n) :
    opticalYeeStep (-dt) ne np (opticalYeeStep dt ne np s) = s := by
  apply Prod.ext
  · funext a x
    unfold opticalYeeStep
    dsimp only
    have hmid :
        (fun a y => (s.1 a y - dt / 2 * s.2 a y) - dt / 2 *
          (s.2 a y + dt * ((ne a y)⁻¹ * opticalCurlB np (fun a z => s.1 a z - dt / 2 * s.2 a z) a y)) -
          -dt / 2 * (s.2 a y + dt * ((ne a y)⁻¹ * opticalCurlB np (fun a z => s.1 a z - dt / 2 * s.2 a z) a y))) =
        (fun a y => s.1 a y - dt / 2 * s.2 a y) := by
      funext b y; ring
    rw [hmid]
    ring
  · funext a x
    unfold opticalYeeStep
    dsimp only
    have hmid :
        (fun a y => (s.1 a y - dt / 2 * s.2 a y) - dt / 2 *
          (s.2 a y + dt * ((ne a y)⁻¹ * opticalCurlB np (fun a z => s.1 a z - dt / 2 * s.2 a z) a y)) -
          -dt / 2 * (s.2 a y + dt * ((ne a y)⁻¹ * opticalCurlB np (fun a z => s.1 a z - dt / 2 * s.2 a z) a y))) =
        (fun a y => s.1 a y - dt / 2 * s.2 a y) := by
      funext b y; ring
    rw [hmid]
    ring

/-! ### 3. Ścisła fala poprzeczna w jednorodnym ośrodku `n₀` (spowolnienie `c_eff = 1 / n₀ = opticalSpeed`) -/

/-- Poprzeczna fala płaska w jednorodnym ośrodku optycznym `n₀ > 0` z przeskalowaną częstością `ω / n₀`. -/
def opticalWaveA (n₀ : ℝ) (mode : ℤ) (t : ℝ) : LinkArray n :=
  maxwellWaveA (n := n) mode (t / n₀)

def opticalWaveE (n₀ : ℝ) (mode : ℤ) (t : ℝ) : LinkArray n :=
  fun a x => n₀⁻¹ * maxwellWaveE (n := n) mode (t / n₀) a x

/-- **Ścisłe rozwiązanie falowe w jednorodnym ośrodku `n₀ > 0` (w szczególności `n₀ = opticalIndex γ Φ`):**
fala poprzeczna propaguje się bez luki masowej z efektywną prędkością `c_eff = n₀⁻¹ = opticalSpeed γ Φ`
i spełnia dokładnie `OpticalMaxwellDynamics` oraz `opticalGauss = 0`. -/
theorem optical_wave_witness {n₀ : ℝ} (hn₀ : 0 < n₀) (mode : ℤ) :
    OpticalMaxwellDynamics (fun _ _ => n₀) (fun _ _ _ => n₀)
      (opticalWaveA (n := n) n₀ mode) (opticalWaveE (n := n) n₀ mode) ∧
    (∀ t x, opticalGauss (fun _ _ => n₀) (opticalWaveE (n := n) n₀ mode t) x = 0) := by
  obtain ⟨hDM, hG, _, _⟩ := maxwell_wave_witness (n := n) 0 1 0 mode
  have hn0ne : n₀ ≠ 0 := hn₀.ne'
  have hcurl_scale (A : LinkArray n) (a : Fin 3) (x : Sites n) :
      opticalCurlB (fun _ _ _ => n₀) A a x = n₀⁻¹ * magnetic A a x := by
    unfold opticalCurlB magnetic coDiv diff
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t a x
    unfold opticalWaveA opticalWaveE
    have hlin : HasDerivAt (fun s : ℝ => s / n₀) n₀⁻¹ t := by
      simpa using (hasDerivAt_id t).div_const n₀
    have hA := (hDM.2.1 (t / n₀) a x).comp t hlin
    refine hA.congr_deriv ?_
    ring
  · intro t a x
    unfold opticalWaveA opticalWaveE
    have hlin : HasDerivAt (fun s : ℝ => s / n₀) n₀⁻¹ t := by
      simpa using (hasDerivAt_id t).div_const n₀
    have hE0 := hDM.2.2 (t / n₀) a x
    rw [zero_mul, sub_zero] at hE0
    have hE := (hE0.comp t hlin).const_mul n₀⁻¹
    refine hE.congr_deriv ?_
    rw [hcurl_scale]
    ring
  · intro t x
    have hGt' := congrFun (hG (t / n₀)) x
    unfold gaussDW at hGt'
    simp only [diracDensity, normSq, zero_mul, sub_zero] at hGt'
    have hD (a : Fin 3) (y : Sites n) :
        n₀ * opticalWaveE (n := n) n₀ mode t a y = maxwellWaveE (n := n) mode (t / n₀) a y := by
      unfold opticalWaveE
      exact mul_inv_cancel_left₀ hn0ne _
    unfold opticalGauss
    have hEq : (fun a y => n₀ * opticalWaveE (n := n) n₀ mode t a y) =
        maxwellWaveE (n := n) mode (t / n₀) := by
      funext a y; exact hD a y
    rw [hEq]
    simpa using hGt'

end OpticalLattice

#print axioms opticalCurlB_vacuum
#print axioms divergence_opticalCurlB_zero
#print axioms optical_ibp
#print axioms opticalEnergy_nonneg
#print axioms opticalMaxwell_energy_conserved
#print axioms opticalMaxwell_gauss_conserved
#print axioms opticalYeeStep_gauss_exact
#print axioms opticalYeeStep_time_reversible
#print axioms optical_wave_witness

end SeedCore.L5_OpticalMaxwellLattice

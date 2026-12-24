import SeedCore.L4_DiracWilsonConservation
import SeedCore.L3_LatticeHodge
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# SeedCore.L4_DiracWilsonWellPosed — Fale EM, globalna jednoznaczność ODE i sprzężony przepływ energii

Domyka w całości uwagę audytową nr 1 z Fali 2 (`05_RAPORT_FALA2_KOMPILACJA.txt`):
1. **Jawny, analityczny świadek poprzecznej fali elektromagnetycznej (`maxwell_wave_witness`):**
   `Ψ = 0`, `A_1(t, x) = cos(ω t) * waveProfile k x`, `E_1(t, x) = ω sin(ω t) * waveProfile k x`
   przy `p = 2π k / n₀`, `ω = 2 sin(p / 2)`:
   - ścisłe rozwiązanie `DiracMaxwellDynamics` z niezerowym `E(t)`, niezerowym `flux A 0 1`
     i dodatnią energią oscylującą między polem elektrycznym a magnetycznym,
   - dokładna kratowa dyspersja falowa `ω² = 4 sin²(p / 2)` i zerowy więz Gaussa `gaussDW = 0`.
2. **Globalne oszacowania a priori (`apriori_bounds_on_Icc`):**
   wzdłuż każdego rozwiązania na przedziale `[a, b]` zawierającym `0`:
   - zachowanie normy fermionowej `∑ x, diracDensity (Ψ t x) = N₀`,
   - jednostajne ograniczenie prądu `|J^{DW}_a(x)| ≤ (1 + |r|) N₀` niezależnie od `(A, E)`,
   - wykładnicze oszacowanie Grönwalla `emPotEnergy (A t) (E t) ≤ (emPotEnergy (A 0) (E 0) + C_J / 18) * exp(18 |t|)`
     (brak eksplozji w skończonym czasie).
3. **Globalne istnienie i jednoznaczność (`diracMaxwell_global_well_posed`):**
   dla KAŻDYCH parametrów `(m, r, q : ℝ)` i KAŻDYCH danych początkowych `(Ψ₀, A₀, E₀)`
   istnieje dokładnie jedno globalne rozwiązanie `sol : ℝ → State n` pełnego sprzężonego układu
   `DiracMaxwellDynamics` dla wszystkich `t : ℝ`.
4. **Nietrywialny, w pełni sprzężony świadek z niezerowym przepływem energii pole ↔ materia
   (`coupled_energy_exchange_witness`):**
   globalne rozwiązanie z `Ψ(0) ≠ 0`, `E(0) ≠ 0`, `J^{DW}(0) ≠ 0`,
   `d/dt matterEnergy|_{t=0} = +|Sites n| > 0`, `d/dt emEnergy|_{t=0} = -|Sites n| < 0`,
   przy ścisłym zachowaniu `totalEnergy` i `gaussDW = 0` dla każdego `t : ℝ`.
5. **Więz Gaussa dla neutralnych danych Diraca** (`dirac_neutral_gauss_solvable`).
   Twierdzenie stosuje zasadę minimum z L3 do źródła `q (ρ − bg)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L4_DiracWilsonWellPosed

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L3_LatticeHodge
open SeedAlternatives hiding pauli
open scoped BigOperators Topology NNReal
open Set Filter

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Jawny analityczny świadek poprzecznej fali elektromagnetycznej -/

def waveK0 (n : Fin 3 → ℕ) (k : ℤ) : ℝ :=
  (k : ℝ) * (2 * Real.pi / (n 0 : ℝ))

def waveOmega0 (n : Fin 3 → ℕ) (k : ℤ) : ℝ :=
  2 * Real.sin (waveK0 n k / 2)

def waveMode0 (k : ℤ) (x : Sites n) : ℂ :=
  modePhase (n := n) (fun a => if a = 0 then k else 0) 0 x

def waveProfile0 (k : ℤ) (x : Sites n) : ℝ :=
  (waveMode0 (n := n) k x).re

def maxwellWaveA (k : ℤ) (t : ℝ) : LinkArray n :=
  fun a x => if a = 1 then Real.cos (waveOmega0 n k * t) * waveProfile0 (n := n) k x else 0

def maxwellWaveE (k : ℤ) (t : ℝ) : LinkArray n :=
  fun a x => if a = 1 then waveOmega0 n k * Real.sin (waveOmega0 n k * t) *
    waveProfile0 (n := n) k x else 0

private theorem waveMode0_after0 (k : ℤ) (x : Sites n) :
    waveMode0 (n := n) k (after 0 x) = rot (waveK0 n k) * waveMode0 (n := n) k x := by
  unfold waveMode0 modePhase after waveK0
  simp only [Function.update_self, ↓reduceIte, map_add, map_one, mul_add, mul_one,
    AddChar.map_add_eq_mul, mul_comm, sampled_rotation (n 0) k]

private theorem waveMode0_before0 (k : ℤ) (x : Sites n) :
    waveMode0 (n := n) k (before 0 x) = rot (-waveK0 n k) * waveMode0 (n := n) k x := by
  have h := waveMode0_after0 (n := n) k (before 0 x)
  rw [after_before] at h
  rw [h, ← mul_assoc, ← rot_reverse, rot_star_mul_self, one_mul]

private theorem waveMode0_after_ne0 {a : Fin 3} (ha : a ≠ 0) (k : ℤ) (x : Sites n) :
    waveMode0 (n := n) k (after a x) = waveMode0 (n := n) k x := by
  unfold waveMode0 modePhase after
  rw [Function.update_of_ne ha.symm]

private theorem waveMode0_before_ne0 {a : Fin 3} (ha : a ≠ 0) (k : ℤ) (x : Sites n) :
    waveMode0 (n := n) k (before a x) = waveMode0 (n := n) k x := by
  unfold waveMode0 modePhase before
  rw [Function.update_of_ne ha.symm]

private theorem waveProfile0_lap (k : ℤ) (x : Sites n) :
    lap (waveProfile0 (n := n) k) x = (waveOmega0 n k) ^ 2 * waveProfile0 (n := n) k x := by
  have hAxis1 : diff 1 (electro (waveProfile0 (n := n) k) 1) x = 0 := by
    unfold diff electro waveProfile0
    simp only [waveMode0_after_ne0 (by decide : (1 : Fin 3) ≠ 0),
      waveMode0_before_ne0 (by decide : (1 : Fin 3) ≠ 0)]
    ring
  have hAxis2 : diff 2 (electro (waveProfile0 (n := n) k) 2) x = 0 := by
    unfold diff electro waveProfile0
    simp only [waveMode0_after_ne0 (by decide : (2 : Fin 3) ≠ 0),
      waveMode0_before_ne0 (by decide : (2 : Fin 3) ≠ 0)]
    ring
  have hAxis0 : diff 0 (electro (waveProfile0 (n := n) k) 0) x =
      (waveOmega0 n k) ^ 2 * waveProfile0 (n := n) k x := by
    unfold diff electro waveProfile0
    rw [after_before]
    have hcos : (2 : ℂ) - rot (waveK0 n k) - rot (-waveK0 n k) =
        (((waveOmega0 n k) ^ 2 : ℝ) : ℂ) := by
      unfold rot waveOmega0
      rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      have hhalf : Real.cos (waveK0 n k) = 1 - 2 * Real.sin (waveK0 n k / 2) ^ 2 := by
        have h2 : waveK0 n k = 2 * (waveK0 n k / 2) := by ring
        conv_lhs => rw [h2, Real.cos_two_mul']
        linarith [Real.cos_sq_add_sin_sq (waveK0 n k / 2)]
      rw [hhalf]
      push_cast
      ring
    have hcomb :
        -((waveMode0 (n := n) k (after 0 x)).re - (waveMode0 (n := n) k x).re) -
        -((waveMode0 (n := n) k x).re - (waveMode0 (n := n) k (before 0 x)).re) =
        (((2 : ℂ) - rot (waveK0 n k) - rot (-waveK0 n k)) * waveMode0 (n := n) k x).re := by
      rw [sub_mul, sub_mul, ← waveMode0_after0, ← waveMode0_before0,
          Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hcomb, hcos, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold lap divergence
  rw [Fin.sum_univ_three, hAxis0, hAxis1, hAxis2]
  ring

theorem maxwellWave_magnetic (k : ℤ) (t : ℝ) (a : Fin 3) (x : Sites n) :
    magnetic (maxwellWaveA (n := n) k t) a x =
      (waveOmega0 n k) ^ 2 * maxwellWaveA (n := n) k t a x := by
  have hdiv : divergence (maxwellWaveA (n := n) k t) = 0 := by
    funext y
    unfold divergence diff maxwellWaveA waveProfile0
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, sub_self, add_zero,
      waveMode0_before_ne0 (by decide : (1 : Fin 3) ≠ 0), Pi.zero_apply]
  rw [curl_lap_identity, hdiv]
  have hel0 : electro (0 : ScalarField n) a x = 0 := by unfold electro; simp
  rw [hel0, sub_zero]
  by_cases ha : a = 1
  · subst ha
    have hscale : maxwellWaveA (n := n) k t 1 =
        fun y => Real.cos (waveOmega0 n k * t) * waveProfile0 (n := n) k y := by
      funext y; simp [maxwellWaveA]
    rw [hscale]
    have hlin : lap (fun y => Real.cos (waveOmega0 n k * t) * waveProfile0 (n := n) k y) x =
        Real.cos (waveOmega0 n k * t) * lap (waveProfile0 (n := n) k) x := by
      unfold lap divergence diff electro
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hlin, waveProfile0_lap]
    ring
  · have hz : maxwellWaveA (n := n) k t a = 0 := by funext y; simp [maxwellWaveA, ha]
    rw [hz]
    simp [lap, divergence, diff, electro]

/-- **Świadek poprzecznej fali elektromagnetycznej:**
rozwiązanie `DiracMaxwellDynamics` z niezerowymi polami `A(t), E(t), flux A 0 1`,
zerowym więzem Gaussa i kratową dyspersją `ω² = 4 sin²(p / 2)`. -/
theorem maxwell_wave_witness (m r q : ℝ) (k : ℤ) :
    DiracMaxwellDynamics (n := n) m r q (fun _ _ => (0, 0))
      (maxwellWaveA (n := n) k) (maxwellWaveE (n := n) k) ∧
    (∀ t, gaussDW q (fun _ => 0) (fun _ => (0, 0)) (maxwellWaveE (n := n) k t) = 0) ∧
    (flux (maxwellWaveA (n := n) k 0) 0 1 0 = Real.cos (waveK0 n k) - 1) ∧
    (∀ t, maxwellWaveE (n := n) k t 1 0 = waveOmega0 n k * Real.sin (waveOmega0 n k * t)) := by
  have h0 : waveProfile0 (n := n) k 0 = 1 := by
    unfold waveProfile0 waveMode0 modePhase
    simp only [Pi.zero_apply, map_zero, mul_zero, AddChar.map_zero_eq_one, Complex.one_re]
  have hp0 (a : Fin 3) : pauli a (0 : SeedPair) = 0 := by
    fin_cases a <;> simp [pauli, linearStep]
  have hH0 (t : ℝ) (x : Sites n) :
      diracWilsonH m r q (maxwellWaveA (n := n) k t) (fun _ => (0, 0)) x = (0, 0) := by
    apply Prod.ext <;>
    · simp [diracWilsonH, massWilsonOp, weylKin, covDiff, wilsonLap, hp0]
  have hJ0 (t : ℝ) (a : Fin 3) (x : Sites n) :
      diracWilsonCurrent r q (maxwellWaveA (n := n) k t) (fun _ => (0, 0)) a x = 0 := by
    simp [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
      pairInner, pauli]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t x
    rw [hH0 t x]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero]
    exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0, hasDerivAt_const t 0⟩
  · intro t a x
    by_cases ha : a = 1
    · subst ha
      simp only [maxwellWaveA, maxwellWaveE, ↓reduceIte]
      have h1 := ((Real.hasDerivAt_cos (waveOmega0 n k * t)).comp t
        ((hasDerivAt_id t).const_mul (waveOmega0 n k))).mul_const (waveProfile0 (n := n) k x)
      refine h1.congr_deriv ?_
      ring
    · simp only [maxwellWaveA, maxwellWaveE, ha, ↓reduceIte, neg_zero]
      exact hasDerivAt_const t 0
  · intro t a x
    rw [maxwellWave_magnetic, hJ0, mul_zero, sub_zero]
    by_cases ha : a = 1
    · subst ha
      simp only [maxwellWaveA, maxwellWaveE, ↓reduceIte]
      have h1 := (((Real.hasDerivAt_sin (waveOmega0 n k * t)).comp t
        ((hasDerivAt_id t).const_mul (waveOmega0 n k))).const_mul (waveOmega0 n k)).mul_const
        (waveProfile0 (n := n) k x)
      refine h1.congr_deriv ?_
      ring
    · simp only [maxwellWaveA, maxwellWaveE, ha, ↓reduceIte, mul_zero]
      exact hasDerivAt_const t 0
  · intro t
    funext x
    unfold gaussDW divergence diff diracDensity maxwellWaveE waveProfile0
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, sub_self, add_zero, normSq, Prod.fst_zero, Prod.snd_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      waveMode0_before_ne0 (by decide : (1 : Fin 3) ≠ 0), Pi.zero_apply]
  · unfold flux maxwellWaveA
    simp only [Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_zero,
      Real.cos_zero, one_mul, zero_add, sub_zero]
    unfold waveProfile0
    rw [waveMode0_after0]
    have h0c : waveMode0 (n := n) k 0 = 1 := by
      unfold waveMode0 modePhase
      simp only [Pi.zero_apply, map_zero, mul_zero, AddChar.map_zero_eq_one]
    rw [h0c, mul_one]
    simp [rot, Complex.cos_ofReal_re]
  · intro t
    simp only [maxwellWaveE, ↓reduceIte, h0, mul_one]

/-! ### 2. Oszacowania a priori (norma, prąd i Grönwall bez eksplozji w skończonym czasie) -/

/-- Dynamika Diraca–Wilsona–Maxwella na podzbiorze czasu `I : Set ℝ`. -/
def DiracMaxwellDynamicsOn (I : Set ℝ) (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop :=
  (∀ t ∈ I, ∀ x,
    HasDerivAt (fun s => (Ψ s x).1.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.1) t ∧
    HasDerivAt (fun s => (Ψ s x).1.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.2) t ∧
    HasDerivAt (fun s => (Ψ s x).2.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.1) t ∧
    HasDerivAt (fun s => (Ψ s x).2.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.2) t) ∧
  (∀ t ∈ I, ∀ a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
  (∀ t ∈ I, ∀ a x, HasDerivAt (fun s => E s a x)
    (magnetic (A t) a x - q * diracWilsonCurrent r q (A t) (Ψ t) a x) t)

def emPotEnergy (A E : LinkArray n) : ℝ :=
  (∑ a : Fin 3, ∑ x : Sites n, (A a x) ^ 2 + ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) / 2

private theorem abs_pairInner_le (u v : SeedPair) :
    ‖pairInner u v‖ ≤ (normSq u + normSq v) / 2 := by
  have h1 : ‖star u.1 * v.1‖ ≤ (‖u.1‖ ^ 2 + ‖v.1‖ ^ 2) / 2 := by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖u.1‖ - ‖v.1‖)]
  have h2 : ‖star u.2 * v.2‖ ≤ (‖u.2‖ ^ 2 + ‖v.2‖ ^ 2) / 2 := by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖u.2‖ - ‖v.2‖)]
  unfold pairInner normSq
  calc ‖star u.1 * v.1 + star u.2 * v.2‖
      ≤ ‖star u.1 * v.1‖ + ‖star u.2 * v.2‖ := norm_add_le _ _
    _ ≤ (‖u.1‖ ^ 2 + ‖v.1‖ ^ 2) / 2 + (‖u.2‖ ^ 2 + ‖v.2‖ ^ 2) / 2 := add_le_add h1 h2
    _ = (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) / 2 := by ring

private theorem normSq_pauli (a : Fin 3) (v : SeedPair) :
    normSq (pauli a v) = normSq v := by
  apply Complex.ofReal_injective
  rw [← pairInner_self, ← pairInner_self, ← pauli_hermitian, pauli_sq]

omit [∀ a, NeZero (n a)] in
private theorem normSq_star_gridLink_smul (q : ℝ) (A : LinkArray n) (a : Fin 3) (x : Sites n)
    (v : SeedPair) :
    normSq (star (gridLink q A a x) • v) = normSq v := by
  apply Complex.ofReal_injective
  rw [← pairInner_self, ← pairInner_self, pairInner_smul_left, pairInner_smul_right,
      ← mul_assoc, star_star]
  have hc : gridLink q A a x * star (gridLink q A a x) = 1 := by
    unfold gridLink
    rw [fourierPhase_eq, mul_comm, rot_star_mul_self]
  rw [hc, one_mul]

/-- Jednostajne punktowe ograniczenie prądu Diraca–Wilsona (niezależne od pola `A` i `E`). -/
theorem diracWilsonCurrent_pointwise_bound (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n)
    (a : Fin 3) (x : Sites n) :
    |diracWilsonCurrent r q A Ψ a x| ≤
      ((1 + |r|) / 2) * (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) := by
  have hCh (s : ℝ) (hs : |s| = 1) (ψ : Sites n → SeedPair) :
      |chiralLinkCurrent s q A ψ a x| ≤ (normSq (ψ x) + normSq (ψ (after a x))) / 2 := by
    unfold chiralLinkCurrent
    rw [abs_mul, hs, one_mul]
    calc |(pairInner (ψ x) (pauli a (star (gridLink q A a x) • ψ (after a x)))).re|
        ≤ ‖pairInner (ψ x) (pauli a (star (gridLink q A a x) • ψ (after a x)))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ (normSq (ψ x) + normSq (pauli a (star (gridLink q A a x) • ψ (after a x)))) / 2 :=
          abs_pairInner_le _ _
      _ = (normSq (ψ x) + normSq (ψ (after a x))) / 2 := by
          rw [normSq_pauli, normSq_star_gridLink_smul]
  have hW : |wilsonLinkCurrent r q A Ψ a x| ≤
      (|r| / 2) * (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) := by
    unfold wilsonLinkCurrent diracDensity
    rw [abs_mul, Complex.add_im]
    have h1 : |(pairInner (Ψ x).1 (star (gridLink q A a x) • (Ψ (after a x)).2)).im| ≤
        (normSq (Ψ x).1 + normSq (Ψ (after a x)).2) / 2 := by
      calc _ ≤ ‖pairInner (Ψ x).1 (star (gridLink q A a x) • (Ψ (after a x)).2)‖ :=
            Complex.abs_im_le_norm _
        _ ≤ (normSq (Ψ x).1 + normSq (star (gridLink q A a x) • (Ψ (after a x)).2)) / 2 :=
            abs_pairInner_le _ _
        _ = (normSq (Ψ x).1 + normSq (Ψ (after a x)).2) / 2 := by rw [normSq_star_gridLink_smul]
    have h2 : |(pairInner (Ψ x).2 (star (gridLink q A a x) • (Ψ (after a x)).1)).im| ≤
        (normSq (Ψ x).2 + normSq (Ψ (after a x)).1) / 2 := by
      calc _ ≤ ‖pairInner (Ψ x).2 (star (gridLink q A a x) • (Ψ (after a x)).1)‖ :=
            Complex.abs_im_le_norm _
        _ ≤ (normSq (Ψ x).2 + normSq (star (gridLink q A a x) • (Ψ (after a x)).1)) / 2 :=
            abs_pairInner_le _ _
        _ = (normSq (Ψ x).2 + normSq (Ψ (after a x)).1) / 2 := by rw [normSq_star_gridLink_smul]
    have hsum : |(pairInner (Ψ x).1 (star (gridLink q A a x) • (Ψ (after a x)).2)).im +
        (pairInner (Ψ x).2 (star (gridLink q A a x) • (Ψ (after a x)).1)).im| ≤
        (normSq (Ψ x).1 + normSq (Ψ x).2 + (normSq (Ψ (after a x)).1 + normSq (Ψ (after a x)).2)) / 2 := by
      calc _ ≤ |(pairInner (Ψ x).1 (star (gridLink q A a x) • (Ψ (after a x)).2)).im| +
               |(pairInner (Ψ x).2 (star (gridLink q A a x) • (Ψ (after a x)).1)).im| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hrnn : 0 ≤ |r| := abs_nonneg r
    nlinarith
  have hD : |diracCurrent q A Ψ a x| ≤ (diracDensity (Ψ x) + diracDensity (Ψ (after a x))) / 2 := by
    unfold diracCurrent diracDensity
    have hL := hCh 1 (by norm_num) (fun y => (Ψ y).1)
    have hR := hCh (-1) (by norm_num) (fun y => (Ψ y).2)
    calc |chiralLinkCurrent 1 q A (fun y => (Ψ y).1) a x +
          chiralLinkCurrent (-1) q A (fun y => (Ψ y).2) a x|
        ≤ |chiralLinkCurrent 1 q A (fun y => (Ψ y).1) a x| +
          |chiralLinkCurrent (-1) q A (fun y => (Ψ y).2) a x| := abs_add_le _ _
      _ ≤ _ := by linarith
  unfold diracWilsonCurrent
  calc |diracCurrent q A Ψ a x + wilsonLinkCurrent r q A Ψ a x|
      ≤ |diracCurrent q A Ψ a x| + |wilsonLinkCurrent r q A Ψ a x| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem flux_sq_sum_le (A : LinkArray n) :
    (∑ x : Sites n, (flux A 0 1 x ^ 2 + flux A 0 2 x ^ 2 + flux A 1 2 x ^ 2)) ≤
      16 * ∑ a : Fin 3, ∑ x : Sites n, (A a x) ^ 2 := by
  have hPair (a b : Fin 3) :
      (∑ x : Sites n, flux A a b x ^ 2) ≤
        8 * (∑ x : Sites n, (A a x) ^ 2) + 8 * (∑ x : Sites n, (A b x) ^ 2) := by
    have hpt (x : Sites n) :
        flux A a b x ^ 2 ≤
          4 * ((A a x) ^ 2 + (A b (after a x)) ^ 2 + (A a (after b x)) ^ 2 + (A b x) ^ 2) := by
      unfold flux
      nlinarith [sq_nonneg (A a x - A b (after a x)), sq_nonneg (A a x + A a (after b x)),
        sq_nonneg (A a x + A b x), sq_nonneg (A b (after a x) + A a (after b x)),
        sq_nonneg (A b (after a x) + A b x), sq_nonneg (A a (after b x) - A b x)]
    have hsum : (∑ x : Sites n, flux A a b x ^ 2) ≤
        ∑ x : Sites n, 4 * ((A a x) ^ 2 + (A b (after a x)) ^ 2 + (A a (after b x)) ^ 2 + (A b x) ^ 2) :=
      Finset.sum_le_sum fun x _ => hpt x
    have hShiftB : (∑ x : Sites n, (A b (after a x)) ^ 2) = ∑ x : Sites n, (A b x) ^ 2 :=
      Equiv.sum_comp (translation (n := n) a) (fun y => (A b y) ^ 2)
    have hShiftA : (∑ x : Sites n, (A a (after b x)) ^ 2) = ∑ x : Sites n, (A a x) ^ 2 :=
      Equiv.sum_comp (translation (n := n) b) (fun y => (A a y) ^ 2)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hShiftB, hShiftA] at hsum
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fin.sum_univ_three]
  linarith [hPair 0 1, hPair 0 2, hPair 1 2]

def currentBoundConst (n : Fin 3 → ℕ) (r q : ℝ) (N₀ : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (Fintype.card (Sites n) : ℝ) * q ^ 2 * ((1 + |r|) * N₀) ^ 2

/-- **Oszacowania a priori na dowolnym przedziale `[a, b]` zawierającym `0`:**
norma fermionowa jest stała, a energia potencjału EM rośnie co najwyżej wykładniczo `exp(18 |t|)`. -/
theorem apriori_bounds_on_Icc (m r q : ℝ) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamicsOn (Icc a b) m r q Ψ A E) :
    let N₀ := ∑ x : Sites n, diracDensity (Ψ 0 x)
    let C_J := currentBoundConst n r q N₀
    (∀ t ∈ Icc a b, (∑ x : Sites n, diracDensity (Ψ t x)) = N₀) ∧
    (∀ t ∈ Icc a b, emPotEnergy (A t) (E t) ≤
      (emPotEnergy (A 0) (E 0) + C_J / 18) * Real.exp (18 * |t|)) := by
  intro N₀ C_J
  have hNormRate (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => ∑ x : Sites n, diracDensity (Ψ s x)) 0 t := by
    have hDens (x : Sites n) :
        HasDerivAt (fun s => diracDensity (Ψ s x))
          (2 * (diracInner (Ψ t x) (diracWilsonH m r q (A t) (Ψ t) x)).im) t := by
      obtain ⟨h11, h12, h21, h22⟩ := hDyn.1 t ht x
      have hsq {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v t) :
          HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (star (f t) * v).re) t := by
        have h1 : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
          funext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [h1]
        have hre : HasDerivAt (fun s => (f s).re) v.re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
        have him : HasDerivAt (fun s => (f s).im) v.im t :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
        refine ((hre.fun_pow 2).add (him.fun_pow 2)).congr_deriv ?_
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have d1 := ((hsq h11).add (hsq h12)).add ((hsq h21).add (hsq h22))
      have hEq : (fun s => diracDensity (Ψ s x)) =
          fun s => (‖(Ψ s x).1.1‖ ^ 2 + ‖(Ψ s x).1.2‖ ^ 2) +
                   (‖(Ψ s x).2.1‖ ^ 2 + ‖(Ψ s x).2.2‖ ^ 2) := by funext s; rfl
      rw [hEq]
      refine d1.congr_deriv ?_
      have hImRe (z w : ℂ) : (star z * (-Complex.I * w)).re = (star z * w).im := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im]; ring
      simp only [diracInner, pairInner, Complex.add_im, hImRe]; ring
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hDens x).congr_deriv ?_
    have hneg :
        (∑ x : Sites n, 2 * (diracInner (Ψ t x) (diracWilsonH m r q (A t) (Ψ t) x)).im) =
        -(∑ x : Sites n, divergence (diracWilsonCurrent r q (A t) (Ψ t)) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      linarith [diracWilson_local_continuity m r q (A t) (Ψ t) x]
    rw [hneg, divergence_sum, neg_zero]
  have hNormConst : ∀ t ∈ Icc a b, (∑ x : Sites n, diracDensity (Ψ t x)) = N₀ := by
    have hconst := constant_of_has_deriv_right_zero
      (f := fun s => ∑ x : Sites n, diracDensity (Ψ s x))
      (fun s hs => (hNormRate s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hNormRate s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    intro t ht
    rw [hconst t ht]
    exact (hconst 0 ⟨ha, hb⟩).symm
  have hWRate (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => emPotEnergy (A s) (E s))
        ((∑ ax : Fin 3, ∑ x : Sites n, A t ax x * (-E t ax x)) +
         (∑ ax : Fin 3, ∑ x : Sites n, E t ax x *
           (magnetic (A t) ax x - q * diracWilsonCurrent r q (A t) (Ψ t) ax x))) t := by
    have hA : HasDerivAt (fun s => ∑ ax : Fin 3, ∑ x : Sites n, (A s ax x) ^ 2)
        (∑ ax : Fin 3, ∑ x : Sites n, 2 * A t ax x * (-E t ax x)) t := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun ax _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
      refine ((hDyn.2.1 t ht ax x).fun_pow 2).congr_deriv ?_
      norm_num
    have hE : HasDerivAt (fun s => ∑ ax : Fin 3, ∑ x : Sites n, (E s ax x) ^ 2)
        (∑ ax : Fin 3, ∑ x : Sites n, 2 * E t ax x *
          (magnetic (A t) ax x - q * diracWilsonCurrent r q (A t) (Ψ t) ax x)) t := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun ax _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ?_
      refine ((hDyn.2.2 t ht ax x).fun_pow 2).congr_deriv ?_
      norm_num
    unfold emPotEnergy
    refine ((hA.add hE).div_const 2).congr_deriv ?_
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun ax _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
  have hAbsRate (t : ℝ) (ht : t ∈ Icc a b) :
      |(∑ ax : Fin 3, ∑ x : Sites n, A t ax x * (-E t ax x)) +
       (∑ ax : Fin 3, ∑ x : Sites n, E t ax x *
         (magnetic (A t) ax x - q * diracWilsonCurrent r q (A t) (Ψ t) ax x))| ≤
      18 * emPotEnergy (A t) (E t) + C_J := by
    have hAE : |∑ ax : Fin 3, ∑ x : Sites n, A t ax x * (-E t ax x)| ≤ emPotEnergy (A t) (E t) := by
      calc _ ≤ ∑ ax : Fin 3, ∑ x : Sites n, |A t ax x * (-E t ax x)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun ax _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ ax : Fin 3, ∑ x : Sites n, ((A t ax x) ^ 2 + (E t ax x) ^ 2) / 2 :=
            Finset.sum_le_sum fun ax _ => Finset.sum_le_sum fun x _ => by
              rw [abs_mul, abs_neg]
              nlinarith [sq_nonneg (|A t ax x| - |E t ax x|), sq_abs (A t ax x), sq_abs (E t ax x)]
        _ = emPotEnergy (A t) (E t) := by
            unfold emPotEnergy
            simp only [← Finset.sum_div, Finset.sum_add_distrib]
    have hMag : |∑ ax : Fin 3, ∑ x : Sites n, E t ax x * magnetic (A t) ax x| ≤
        16 * emPotEnergy (A t) (E t) := by
      rw [magnetic_variation_identity (E t) (A t)]
      have h1 : |∑ x : Sites n,
            (flux (E t) 0 1 x * flux (A t) 0 1 x +
             flux (E t) 0 2 x * flux (A t) 0 2 x +
             flux (E t) 1 2 x * flux (A t) 1 2 x)| ≤
          (∑ x : Sites n, (flux (E t) 0 1 x ^ 2 + flux (E t) 0 2 x ^ 2 + flux (E t) 1 2 x ^ 2)) / 2 +
          (∑ x : Sites n, (flux (A t) 0 1 x ^ 2 + flux (A t) 0 2 x ^ 2 + flux (A t) 1 2 x ^ 2)) / 2 := by
        calc _ ≤ ∑ x : Sites n, |flux (E t) 0 1 x * flux (A t) 0 1 x +
              flux (E t) 0 2 x * flux (A t) 0 2 x + flux (E t) 1 2 x * flux (A t) 1 2 x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Sites n,
              ((flux (E t) 0 1 x ^ 2 + flux (E t) 0 2 x ^ 2 + flux (E t) 1 2 x ^ 2) / 2 +
               (flux (A t) 0 1 x ^ 2 + flux (A t) 0 2 x ^ 2 + flux (A t) 1 2 x ^ 2) / 2) :=
              Finset.sum_le_sum fun x _ => by
                have p1 : |flux (E t) 0 1 x * flux (A t) 0 1 x| ≤
                    (flux (E t) 0 1 x ^ 2 + flux (A t) 0 1 x ^ 2) / 2 := by
                  rw [abs_mul]; nlinarith [sq_nonneg (|flux (E t) 0 1 x| - |flux (A t) 0 1 x|),
                    sq_abs (flux (E t) 0 1 x), sq_abs (flux (A t) 0 1 x)]
                have p2 : |flux (E t) 0 2 x * flux (A t) 0 2 x| ≤
                    (flux (E t) 0 2 x ^ 2 + flux (A t) 0 2 x ^ 2) / 2 := by
                  rw [abs_mul]; nlinarith [sq_nonneg (|flux (E t) 0 2 x| - |flux (A t) 0 2 x|),
                    sq_abs (flux (E t) 0 2 x), sq_abs (flux (A t) 0 2 x)]
                have p3 : |flux (E t) 1 2 x * flux (A t) 1 2 x| ≤
                    (flux (E t) 1 2 x ^ 2 + flux (A t) 1 2 x ^ 2) / 2 := by
                  rw [abs_mul]; nlinarith [sq_nonneg (|flux (E t) 1 2 x| - |flux (A t) 1 2 x|),
                    sq_abs (flux (E t) 1 2 x), sq_abs (flux (A t) 1 2 x)]
                have ha1 := abs_add_le (flux (E t) 0 1 x * flux (A t) 0 1 x +
                  flux (E t) 0 2 x * flux (A t) 0 2 x) (flux (E t) 1 2 x * flux (A t) 1 2 x)
                have ha2 := abs_add_le (flux (E t) 0 1 x * flux (A t) 0 1 x)
                  (flux (E t) 0 2 x * flux (A t) 0 2 x)
                linarith
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      have hB1 := flux_sq_sum_le (E t)
      have hB2 := flux_sq_sum_le (A t)
      unfold emPotEnergy
      linarith
    have hCur : |∑ ax : Fin 3, ∑ x : Sites n, E t ax x * (q * diracWilsonCurrent r q (A t) (Ψ t) ax x)| ≤
        emPotEnergy (A t) (E t) + C_J := by
      have hJpt (ax : Fin 3) (x : Sites n) :
          |diracWilsonCurrent r q (A t) (Ψ t) ax x| ≤ (1 + |r|) * N₀ := by
        have h1 := diracWilsonCurrent_pointwise_bound r q (A t) (Ψ t) ax x
        have hnn (y : Sites n) : 0 ≤ diracDensity (Ψ t y) := by
          unfold diracDensity normSq; positivity
        have hle1 : diracDensity (Ψ t x) ≤ N₀ := by
          rw [← hNormConst t ht]
          exact Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
        have hle2 : diracDensity (Ψ t (after ax x)) ≤ N₀ := by
          rw [← hNormConst t ht]
          exact Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ (after ax x))
        have hr : 0 ≤ 1 + |r| := by positivity
        nlinarith
      have hsum : |∑ ax : Fin 3, ∑ x : Sites n,
            E t ax x * (q * diracWilsonCurrent r q (A t) (Ψ t) ax x)| ≤
          (∑ ax : Fin 3, ∑ x : Sites n, (E t ax x) ^ 2) / 2 +
          (∑ ax : Fin 3, ∑ x : Sites n, (q * ((1 + |r|) * N₀)) ^ 2) / 2 := by
        calc _ ≤ ∑ ax : Fin 3, ∑ x : Sites n,
              |E t ax x * (q * diracWilsonCurrent r q (A t) (Ψ t) ax x)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun ax _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ ax : Fin 3, ∑ x : Sites n,
              ((E t ax x) ^ 2 / 2 + (q * ((1 + |r|) * N₀)) ^ 2 / 2) :=
              Finset.sum_le_sum fun ax _ => Finset.sum_le_sum fun x _ => by
                rw [abs_mul, abs_mul]
                have hqJ : |q| * |diracWilsonCurrent r q (A t) (Ψ t) ax x| ≤
                    |q| * ((1 + |r|) * N₀) := mul_le_mul_of_nonneg_left (hJpt ax x) (abs_nonneg q)
                have hsq1 : (|q| * ((1 + |r|) * N₀)) ^ 2 = (q * ((1 + |r|) * N₀)) ^ 2 := by
                  rw [mul_pow, sq_abs]; ring
                have hE := sq_nonneg (|E t ax x| - |q| * ((1 + |r|) * N₀))
                nlinarith [sq_abs (E t ax x), abs_nonneg (E t ax x), hqJ, hsq1, hE]
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.sum_div]
      have hconst : (∑ ax : Fin 3, ∑ x : Sites n, (q * ((1 + |r|) * N₀)) ^ 2) / 2 = C_J := by
        unfold C_J currentBoundConst
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hAnn : 0 ≤ ∑ ax : Fin 3, ∑ x : Sites n, (A t ax x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      unfold emPotEnergy
      linarith
    have hsplit :
        (∑ ax : Fin 3, ∑ x : Sites n, E t ax x *
          (magnetic (A t) ax x - q * diracWilsonCurrent r q (A t) (Ψ t) ax x)) =
        (∑ ax : Fin 3, ∑ x : Sites n, E t ax x * magnetic (A t) ax x) -
        (∑ ax : Fin 3, ∑ x : Sites n, E t ax x * (q * diracWilsonCurrent r q (A t) (Ψ t) ax x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ax _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit]
    have h1 := abs_add_le (∑ ax : Fin 3, ∑ x : Sites n, A t ax x * (-E t ax x))
      ((∑ ax : Fin 3, ∑ x : Sites n, E t ax x * magnetic (A t) ax x) -
       (∑ ax : Fin 3, ∑ x : Sites n, E t ax x * (q * diracWilsonCurrent r q (A t) (Ψ t) ax x)))
    have h2 := abs_sub (∑ ax : Fin 3, ∑ x : Sites n, E t ax x * magnetic (A t) ax x)
      (∑ ax : Fin 3, ∑ x : Sites n, E t ax x * (q * diracWilsonCurrent r q (A t) (Ψ t) ax x))
    linarith
  refine ⟨hNormConst, fun t ht => ?_⟩
  by_cases h0 : 0 ≤ t
  · rw [abs_of_nonneg h0]
    let g : ℝ → ℝ := fun s => Real.exp (-18 * s) * (emPotEnergy (A s) (E s) + C_J / 18)
    have hanti : AntitoneOn g (Icc 0 b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) ?_ ?_ ?_
      · intro s hs
        have hhs : s ∈ Icc a b := ⟨ha.trans hs.1, hs.2⟩
        exact (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-18))).mul
          ((hWRate s hhs).add (hasDerivAt_const s (C_J / 18)))).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hhs : s ∈ Icc a b := ⟨ha.trans hs.1.le, hs.2.le⟩
        exact (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-18))).mul
          ((hWRate s hhs).add (hasDerivAt_const s (C_J / 18)))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hhs : s ∈ Icc a b := ⟨ha.trans hs.1.le, hs.2.le⟩
        have hd := (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-18))).mul
          ((hWRate s hhs).add (hasDerivAt_const s (C_J / 18))))
        rw [show deriv g s = _ from hd.deriv]
        simp only [Function.comp_apply, id_eq, Pi.add_apply, mul_one, add_zero]
        have habs := (abs_le.mp (hAbsRate s hhs)).2
        have hexp : 0 < Real.exp (-18 * s) := Real.exp_pos _
        nlinarith [mul_le_mul_of_nonneg_left habs hexp.le]
    have hle := hanti ⟨le_rfl, hb⟩ ⟨h0, ht.2⟩ h0
    dsimp only [g] at hle
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (18 * t)).le
    have hcancel : Real.exp (-18 * t) * (emPotEnergy (A t) (E t) + C_J / 18) * Real.exp (18 * t) =
        emPotEnergy (A t) (E t) + C_J / 18 := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    have hCnn : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
    linarith
  · push Not at h0
    rw [abs_of_neg h0]
    let g : ℝ → ℝ := fun s => Real.exp (18 * s) * (emPotEnergy (A s) (E s) + C_J / 18)
    have hmono : MonotoneOn g (Icc a 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a 0) ?_ ?_ ?_
      · intro s hs
        have hhs : s ∈ Icc a b := ⟨hs.1, hs.2.trans hb⟩
        exact (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul 18)).mul
          ((hWRate s hhs).add (hasDerivAt_const s (C_J / 18)))).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hhs : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans hb⟩
        exact (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul 18)).mul
          ((hWRate s hhs).add (hasDerivAt_const s (C_J / 18)))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hhs : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans hb⟩
        have hd := (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul 18)).mul
          ((hWRate s hhs).add (hasDerivAt_const s (C_J / 18))))
        rw [show deriv g s = _ from hd.deriv]
        simp only [Function.comp_apply, id_eq, Pi.add_apply, mul_one, add_zero]
        have habs := (abs_le.mp (hAbsRate s hhs)).1
        have hexp : 0 < Real.exp (18 * s) := Real.exp_pos _
        nlinarith [mul_le_mul_of_nonneg_left habs hexp.le]
    have hle := hmono ⟨ht.1, h0.le⟩ ⟨ha, le_rfl⟩ h0.le
    dsimp only [g] at hle
    simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (18 * (-t))).le
    have hcancel : Real.exp (18 * t) * (emPotEnergy (A t) (E t) + C_J / 18) * Real.exp (18 * (-t)) =
        emPotEnergy (A t) (E t) + C_J / 18 := by
      rw [mul_right_comm, ← Real.exp_add]
      simp
    have hCnn : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
    linarith

/-! ### 3. Przestrzeń fazowa `State n`, gładkość `C¹` i globalna jednoznaczność -/

abbrev State (n : Fin 3 → ℕ) : Type := DiracField n × LinkArray n × LinkArray n

def speed (m r q : ℝ) (s : State n) : State n :=
  (fun x => ((-Complex.I) • (diracWilsonH m r q s.2.1 s.1 x).1,
             (-Complex.I) • (diracWilsonH m r q s.2.1 s.1 x).2),
   -s.2.2,
   fun a x => magnetic s.2.1 a x - q * diracWilsonCurrent r q s.2.1 s.1 a x)

omit [∀ a, NeZero (n a)] in
/-- Pochodna trajektorii w `State n` liczona po składowych (wersja ogólna względem prędkości `w`). -/
private theorem hasDerivAt_state_iff (u : ℝ → State n) (w : State n) (t : ℝ) :
    HasDerivAt u w t ↔
      ((∀ x,
        HasDerivAt (fun s => ((u s).1 x).1.1) (w.1 x).1.1 t ∧
        HasDerivAt (fun s => ((u s).1 x).1.2) (w.1 x).1.2 t ∧
        HasDerivAt (fun s => ((u s).1 x).2.1) (w.1 x).2.1 t ∧
        HasDerivAt (fun s => ((u s).1 x).2.2) (w.1 x).2.2 t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.1 a x) (w.2.1 a x) t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.2 a x) (w.2.2 a x) t)) := by
  constructor
  · intro h
    have h1 : HasDerivAt (fun s => (u s).1) w.1 t :=
      (ContinuousLinearMap.fst ℝ (DiracField n) (LinkArray n × LinkArray n)).hasFDerivAt.comp_hasDerivAt t h
    have h2 : HasDerivAt (fun s => (u s).2) w.2 t :=
      (ContinuousLinearMap.snd ℝ (DiracField n) (LinkArray n × LinkArray n)).hasFDerivAt.comp_hasDerivAt t h
    have hA : HasDerivAt (fun s => (u s).2.1) w.2.1 t :=
      (ContinuousLinearMap.fst ℝ (LinkArray n) (LinkArray n)).hasFDerivAt.comp_hasDerivAt t h2
    have hE : HasDerivAt (fun s => (u s).2.2) w.2.2 t :=
      (ContinuousLinearMap.snd ℝ (LinkArray n) (LinkArray n)).hasFDerivAt.comp_hasDerivAt t h2
    refine ⟨fun x => ?_, fun a x => hasDerivAt_pi.mp (hasDerivAt_pi.mp hA a) x,
      fun a x => hasDerivAt_pi.mp (hasDerivAt_pi.mp hE a) x⟩
    have hx : HasDerivAt (fun s => (u s).1 x) (w.1 x) t := hasDerivAt_pi.mp h1 x
    have hxL : HasDerivAt (fun s => ((u s).1 x).1) (w.1 x).1 t :=
      (ContinuousLinearMap.fst ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t hx
    have hxR : HasDerivAt (fun s => ((u s).1 x).2) (w.1 x).2 t :=
      (ContinuousLinearMap.snd ℝ SeedPair SeedPair).hasFDerivAt.comp_hasDerivAt t hx
    exact ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxL,
           (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxL,
           (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxR,
           (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hxR⟩
  · rintro ⟨hΨ, hA, hE⟩
    have dΨ : HasDerivAt (fun s => (u s).1) w.1 t :=
      hasDerivAt_pi.mpr fun x =>
        ((hΨ x).1.prodMk (hΨ x).2.1).prodMk ((hΨ x).2.2.1.prodMk (hΨ x).2.2.2)
    have dA : HasDerivAt (fun s => (u s).2.1) w.2.1 t :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => hA a x
    have dE : HasDerivAt (fun s => (u s).2.2) w.2.2 t :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun x => hE a x
    exact dΨ.prodMk (dA.prodMk dE)

theorem hasDerivAt_speed_iff_pointwise (m r q : ℝ) (u : ℝ → State n) (t : ℝ) :
    HasDerivAt u (speed m r q (u t)) t ↔
      ((∀ x,
        HasDerivAt (fun s => ((u s).1 x).1.1) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1 x).1.1) t ∧
        HasDerivAt (fun s => ((u s).1 x).1.2) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1 x).1.2) t ∧
        HasDerivAt (fun s => ((u s).1 x).2.1) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1 x).2.1) t ∧
        HasDerivAt (fun s => ((u s).1 x).2.2) (-Complex.I * (diracWilsonH m r q (u t).2.1 (u t).1 x).2.2) t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.1 a x) (-(u t).2.2 a x) t) ∧
       (∀ a x, HasDerivAt (fun s => (u s).2.2 a x)
         (magnetic (u t).2.1 a x - q * diracWilsonCurrent r q (u t).2.1 (u t).1 a x) t)) := by
  rw [hasDerivAt_state_iff]
  simp only [speed, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.neg_apply]

theorem hasDerivAt_speed_iff_dynamics (m r q : ℝ) (u : ℝ → State n) :
    (∀ t, HasDerivAt u (speed m r q (u t)) t) ↔
      DiracMaxwellDynamics m r q (fun t => (u t).1) (fun t => (u t).2.1) (fun t => (u t).2.2) := by
  constructor
  · intro h
    exact ⟨fun t x => ((hasDerivAt_speed_iff_pointwise m r q u t).mp (h t)).1 x,
           fun t a x => ((hasDerivAt_speed_iff_pointwise m r q u t).mp (h t)).2.1 a x,
           fun t a x => ((hasDerivAt_speed_iff_pointwise m r q u t).mp (h t)).2.2 a x⟩
  · intro h t
    exact (hasDerivAt_speed_iff_pointwise m r q u t).mpr ⟨h.1 t, h.2.1 t, h.2.2 t⟩

theorem speed_contDiff (m r q : ℝ) : ContDiff ℝ 1 (speed (n := n) m r q) := by
  have hofR : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hconj : ContDiff ℝ 1 (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  have hrot : ContDiff ℝ 1 rot := by
    have hfun : rot = fun θ : ℝ => (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) :=
      funext rot_eq_cos_sin
    rw [hfun]
    fun_prop
  have hlink (a : Fin 3) (x : Sites n) :
      ContDiff ℝ 1 (fun s : State n => gridLink q s.2.1 a x) := by
    have hfun : (fun s : State n => gridLink q s.2.1 a x) = fun s => rot (q * s.2.1 a x) := by
      funext s; unfold gridLink; exact fourierPhase_eq _
    rw [hfun]
    exact hrot.comp (by fun_prop)
  have hlin (c₁ c₂ c₃ c₄ : ℂ) : ContDiff ℝ 1 (linearStep c₁ c₂ c₃ c₄) := by
    unfold linearStep; fun_prop
  have hP (a : Fin 3) : ContDiff ℝ 1 (pauli a) := by
    fin_cases a <;> exact hlin _ _ _ _
  have hPsi : ContDiff ℝ 1 (fun s : State n => (speed m r q s).1) := by
    refine contDiff_pi.mpr fun x => ?_
    simp only [speed, diracWilsonH, massWilsonOp, weylKin, covDiff, wilsonLap,
      Fin.sum_univ_three, pauli, linearStep]
    have hL := hlink
    fun_prop
  have hA : ContDiff ℝ 1 (fun s : State n => (speed m r q s).2.1) := by
    simp only [speed]; fun_prop
  have hE : ContDiff ℝ 1 (fun s : State n => (speed m r q s).2.2) := by
    refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_
    simp only [speed, magnetic, coDiv, diff, flux, diracWilsonCurrent, diracCurrent,
      chiralLinkCurrent, wilsonLinkCurrent, pairInner, Fin.sum_univ_three]
    have hL := hlink
    have hPa : ContDiff ℝ 1 (pauli a) := hP a
    generalize pauli a = P at hPa ⊢
    fun_prop
  exact hPsi.prodMk (hA.prodMk hE)

omit [∀ a, NeZero (n a)] in
/-- Kontrola normy supremum `State n` przez `totalNorm` i `emPotEnergy`. -/
theorem state_norm_le_of_energy (s : State n) :
    ‖s‖ ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1 x)) +
          Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) := by
  have hN : ‖s.1‖ ≤ Real.sqrt (∑ x : Sites n, diracDensity (s.1 x)) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro x
    have hnn (y : Sites n) : 0 ≤ diracDensity (s.1 y) := by unfold diracDensity normSq; positivity
    have hle : diracDensity (s.1 x) ≤ ∑ y : Sites n, diracDensity (s.1 y) :=
      Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
    have hcomp (z : ℂ) (hz : ‖z‖ ^ 2 ≤ diracDensity (s.1 x)) :
        ‖z‖ ≤ Real.sqrt (∑ y : Sites n, diracDensity (s.1 y)) := by
      rw [← Real.sqrt_sq (norm_nonneg z)]
      exact Real.sqrt_le_sqrt (hz.trans hle)
    simp only [Prod.norm_def, max_le_iff]
    unfold diracDensity normSq at hcomp ⊢
    exact ⟨⟨hcomp (s.1 x).1.1 (by nlinarith [sq_nonneg ‖(s.1 x).1.2‖, sq_nonneg ‖(s.1 x).2.1‖, sq_nonneg ‖(s.1 x).2.2‖]),
            hcomp (s.1 x).1.2 (by nlinarith [sq_nonneg ‖(s.1 x).1.1‖, sq_nonneg ‖(s.1 x).2.1‖, sq_nonneg ‖(s.1 x).2.2‖])⟩,
           ⟨hcomp (s.1 x).2.1 (by nlinarith [sq_nonneg ‖(s.1 x).1.1‖, sq_nonneg ‖(s.1 x).1.2‖, sq_nonneg ‖(s.1 x).2.2‖]),
            hcomp (s.1 x).2.2 (by nlinarith [sq_nonneg ‖(s.1 x).1.1‖, sq_nonneg ‖(s.1 x).1.2‖, sq_nonneg ‖(s.1 x).2.1‖])⟩⟩
  have hEM : ‖s.2‖ ≤ Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) := by
    have h2 : 2 * emPotEnergy s.2.1 s.2.2 =
        (∑ a : Fin 3, ∑ x : Sites n, (s.2.1 a x) ^ 2) +
        (∑ a : Fin 3, ∑ x : Sites n, (s.2.2 a x) ^ 2) := by unfold emPotEnergy; ring
    have hAnn : 0 ≤ ∑ a : Fin 3, ∑ x : Sites n, (s.2.1 a x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEnn : 0 ≤ ∑ a : Fin 3, ∑ x : Sites n, (s.2.2 a x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA : ‖s.2.1‖ ≤ Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro a
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro x
      have h1 : (s.2.1 a x) ^ 2 ≤ ∑ y : Sites n, (s.2.1 a y) ^ 2 :=
        Finset.single_le_sum (fun y _ => sq_nonneg _) (Finset.mem_univ x)
      have h2' : (∑ y : Sites n, (s.2.1 a y) ^ 2) ≤ ∑ b : Fin 3, ∑ y : Sites n, (s.2.1 b y) ^ 2 :=
        Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      rw [← Real.sqrt_sq (norm_nonneg (s.2.1 a x)), Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hE : ‖s.2.2‖ ≤ Real.sqrt (2 * emPotEnergy s.2.1 s.2.2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro a
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro x
      have h1 : (s.2.2 a x) ^ 2 ≤ ∑ y : Sites n, (s.2.2 a y) ^ 2 :=
        Finset.single_le_sum (fun y _ => sq_nonneg _) (Finset.mem_univ x)
      have h2' : (∑ y : Sites n, (s.2.2 a y) ^ 2) ≤ ∑ b : Fin 3, ∑ y : Sites n, (s.2.2 b y) ^ 2 :=
        Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      rw [← Real.sqrt_sq (norm_nonneg (s.2.2 a x)), Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [Prod.norm_def]
    exact max_le hA hE
  rw [Prod.norm_def]
  exact max_le (hN.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    (hEM.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))

/-- **Twierdzenie o globalnym istnieniu i jednoznaczności (`DiracMaxwellDynamics`):**
dla dowolnych `(m, r, q : ℝ)` oraz dowolnych danych początkowych `(Ψ₀, A₀, E₀)` na torusie `Sites n`
istnieje dokładnie jedno globalne rozwiązanie `sol : ℝ → State n` dla wszystkich `t : ℝ`. -/
theorem diracMaxwell_global_well_posed (m r q : ℝ)
    (Ψ₀ : DiracField n) (A₀ E₀ : LinkArray n) :
    ∃! sol : ℝ → State n,
      sol 0 = (Ψ₀, A₀, E₀) ∧
      DiracMaxwellDynamics m r q
        (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) := by
  let x₀ : State n := (Ψ₀, A₀, E₀)
  let N₀ : ℝ := ∑ x : Sites n, diracDensity (Ψ₀ x)
  let C_J : ℝ := currentBoundConst n r q N₀
  -- Oszacowanie promienia R(T) dla dowolnego horyzontu T ≥ 0
  let Rbound : ℝ → ℝ := fun T =>
    Real.sqrt N₀ + Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1
  -- 1. Jednoznaczność na dowolnym symetrycznym przedziale [-T, T] (Grönwall w Mathlib)
  have hUniqueIcc (T : ℝ) (hT : 0 < T) (u v : ℝ → State n)
      (hu0 : u 0 = x₀) (hv0 : v 0 = x₀)
      (hu : ∀ t ∈ Icc (-T) T, HasDerivAt u (speed m r q (u t)) t)
      (hv : ∀ t ∈ Icc (-T) T, HasDerivAt v (speed m r q (v t)) t) :
      ∀ t ∈ Icc (-T) T, u t = v t := by
    have hcontU : ContinuousOn u (Icc (-T) T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hcontV : ContinuousOn v (Icc (-T) T) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
    have hcomp : IsCompact (u '' Icc (-T) T ∪ v '' Icc (-T) T) :=
      (isCompact_Icc.image_of_continuousOn hcontU).union (isCompact_Icc.image_of_continuousOn hcontV)
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : State n)
    obtain ⟨K, hK⟩ := (speed_contDiff (n := n) m r q).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_closedBall (0 : State n) R) (isCompact_closedBall (0 : State n) R)
    intro t ht
    exact ODE_solution_unique_of_mem_Icc (v := fun _ y => speed m r q y)
      (s := fun _ => Metric.closedBall (0 : State n) R) (t₀ := 0)
      (fun _ _ => hK) ⟨by linarith, hT⟩ hcontU
      (fun s hs => hu s (Ioo_subset_Icc_self hs))
      (fun s hs => hR (Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
      hcontV (fun s hs => hv s (Ioo_subset_Icc_self hs))
      (fun s hs => hR (Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
      (hu0.trans hv0.symm) ht
  -- 2a. Wspólne oszacowanie a priori: prawdziwe rozwiązanie na [lo, hi] ∋ 0 ma ‖u‖ ≤ R(T) - 1
  have hBoundOn (T : ℝ) (u : ℝ → State n) (hu0 : u 0 = x₀) (lo hi : ℝ)
      (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hloT : -T ≤ lo) (hhiT : hi ≤ T)
      (hDer : ∀ s ∈ Icc lo hi, HasDerivAt u (speed m r q (u s)) s) :
      ∀ s ∈ Icc lo hi, ‖u s‖ ≤ Rbound T - 1 := by
    have hDyn : DiracMaxwellDynamicsOn (Icc lo hi) m r q
        (fun s => (u s).1) (fun s => (u s).2.1) (fun s => (u s).2.2) :=
      ⟨fun s hs x => ((hasDerivAt_speed_iff_pointwise m r q u s).mp (hDer s hs)).1 x,
       fun s hs a x => ((hasDerivAt_speed_iff_pointwise m r q u s).mp (hDer s hs)).2.1 a x,
       fun s hs a x => ((hasDerivAt_speed_iff_pointwise m r q u s).mp (hDer s hs)).2.2 a x⟩
    have hab := apriori_bounds_on_Icc m r q hlo hhi
      (fun s => (u s).1) (fun s => (u s).2.1) (fun s => (u s).2.2) hDyn
    have h0 : u 0 = (Ψ₀, A₀, E₀) := hu0
    intro s hs
    have hN : (∑ x : Sites n, diracDensity ((u s).1 x)) = N₀ := by
      have h := hab.1 s hs
      simp only [h0] at h
      exact h
    have hE : emPotEnergy (u s).2.1 (u s).2.2 ≤
        (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * |s|) := by
      have h := hab.2 s hs
      simp only [h0] at h
      exact h
    have hsT : |s| ≤ T := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hexp : Real.exp (18 * |s|) ≤ Real.exp (18 * T) := Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ emPotEnergy A₀ E₀ + C_J / 18 := by
      have h1 : 0 ≤ emPotEnergy A₀ E₀ := by unfold emPotEnergy; positivity
      have h2 : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
      linarith
    have hst := state_norm_le_of_energy (u s)
    rw [hN] at hst
    have hsq : Real.sqrt (2 * emPotEnergy (u s).2.1 (u s).2.2) ≤
        Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hexp hnn])
    show ‖u s‖ ≤ Real.sqrt N₀ +
      Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1 - 1
    linarith
  -- 2b. Istnienie rozwiązania na każdym przedziale [-T, T] przez gładkie obcięcie + barierę a priori
  have hExistsIcc (T : ℝ) (hT : 0 < T) :
      ∃ u : ℝ → State n, u 0 = x₀ ∧ ∀ t ∈ Icc (-T) T, HasDerivAt u (speed m r q (u t)) t := by
    have hRpos : 0 < Rbound T := by
      show 0 < Real.sqrt N₀ +
        Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1
      positivity
    let χ : ContDiffBump (0 : State n) := ⟨Rbound T, Rbound T + 1, hRpos, by linarith⟩
    let vR : State n → State n := fun y => ContDiffBump.toFun χ y • speed m r q y
    have hχ : ContDiff ℝ 1 (ContDiffBump.toFun χ) := χ.contDiff
    have hvR_contDiff : ContDiff ℝ 1 vR := hχ.smul (speed_contDiff m r q)
    have hvR_supp : HasCompactSupport vR :=
      χ.hasCompactSupport.smul_right (f' := speed m r q)
    obtain ⟨C, hC⟩ := hvR_contDiff.continuous.bounded_above_of_compact_support hvR_supp
    let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    have hM : ∀ y, ‖vR y‖ ≤ (M : ℝ) := fun y => (hC y).trans (le_max_left _ _)
    let Tp : ℝ≥0 := ⟨T + 1, by linarith⟩
    let aR : ℝ≥0 := M * Tp
    obtain ⟨K, hK⟩ := hvR_contDiff.contDiffOn.exists_lipschitzOnWith
      (s := Metric.closedBall x₀ (aR : ℝ)) one_ne_zero (convex_closedBall _ _)
      (isCompact_closedBall _ _)
    -- Rozwiązanie globalnego obciętego układu vR na [-(T + 1), T + 1]
    have hPL : IsPicardLindelof (fun _ : ℝ => vR) (tmin := -(T + 1)) (tmax := T + 1)
        ⟨0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩ x₀ aR 0 M K :=
      IsPicardLindelof.of_time_independent (fun y _ => hM y) hK (by
        have h1 : ((aR : ℝ≥0) : ℝ) = (M : ℝ) * (T + 1) := NNReal.coe_mul M Tp
        rw [h1]
        simp)
    obtain ⟨u, hu0, huDeriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hu0' : u 0 = x₀ := hu0
    have huOpen (t : ℝ) (ht : t ∈ Icc (-T) T) : HasDerivAt u (vR (u t)) t := by
      have hmem : Icc (-(T + 1)) (T + 1) ∈ 𝓝 t :=
        Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      exact (huDeriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt hmem
    have hTrue (t : ℝ) (ht : t ∈ Icc (-T) T) (hy : ‖u t‖ ≤ Rbound T) :
        HasDerivAt u (speed m r q (u t)) t := by
      have h := huOpen t ht
      have hχ1 : ContDiffBump.toFun χ (u t) = 1 :=
        χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hy)
      have h1 : vR (u t) = speed m r q (u t) := by
        show ContDiffBump.toFun χ (u t) • speed m r q (u t) = speed m r q (u t)
        rw [hχ1, one_smul]
      rwa [h1] at h
    have hcontN : ContinuousOn (fun t => ‖u t‖) (Icc (-T) T) :=
      fun t ht => (huOpen t ht).continuousAt.norm.continuousWithinAt
    have hR0 : ‖u 0‖ ≤ Rbound T - 1 := by
      rw [hu0']
      have hb : ‖x₀‖ ≤ Real.sqrt N₀ + Real.sqrt (2 * emPotEnergy A₀ E₀) :=
        state_norm_le_of_energy x₀
      have hexp1 : 1 ≤ Real.exp (18 * T) := Real.one_le_exp (by linarith)
      have hCnn : 0 ≤ C_J / 18 := by unfold C_J currentBoundConst; positivity
      have hEmnn : 0 ≤ emPotEnergy A₀ E₀ := by unfold emPotEnergy; positivity
      have hsq : Real.sqrt (2 * emPotEnergy A₀ E₀) ≤
          Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hexp1 (add_nonneg hEmnn hCnn)])
      show ‖x₀‖ ≤ Real.sqrt N₀ +
        Real.sqrt (2 * (emPotEnergy A₀ E₀ + C_J / 18) * Real.exp (18 * T)) + 1 - 1
      linarith
    -- Bariera dla t ≥ 0: pierwsza chwila τ = inf S wyjścia z kuli prowadzi do sprzeczności
    have hStayPos : ∀ t ∈ Icc 0 T, ‖u t‖ < Rbound T := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := Icc 0 T ∩ (fun t => ‖u t‖) ⁻¹' Ici (Rbound T)
      have hSne : S.Nonempty := by
        obtain ⟨t1, ht1, ht1R⟩ := hnot
        exact ⟨t1, ht1, ht1R⟩
      have hSbd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
      have hSclosed : IsClosed S :=
        (hcontN.mono (Icc_subset_Icc (by linarith) le_rfl)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let τ := sInf S
      have hτS : τ ∈ S := hSclosed.csInf_mem hSne hSbd
      have hτ0 : 0 ≤ τ := hτS.1.1
      have hτT : τ ≤ T := hτS.1.2
      have hbelow : ∀ s ∈ Icc 0 τ, ‖u s‖ ≤ Rbound T := by
        have hlt : ∀ s ∈ Ico 0 τ, ‖u s‖ ≤ Rbound T := by
          intro s hs
          by_contra hgt
          push Not at hgt
          have : τ ≤ s := csInf_le hSbd ⟨⟨hs.1, hs.2.le.trans hτT⟩, hgt.le⟩
          linarith [hs.2]
        intro s hs
        rcases hs.2.lt_or_eq with hsτ | hsτ
        · exact hlt s ⟨hs.1, hsτ⟩
        · rw [hsτ]
          rcases eq_or_lt_of_le hτ0 with h0 | h0
          · rw [← h0]; linarith [hR0]
          · have hcl : τ ∈ closure (Ico 0 τ) := by
              rw [closure_Ico h0.ne]; exact ⟨hτ0, le_rfl⟩
            exact ContinuousWithinAt.closure_le hcl
              ((hcontN τ ⟨by linarith, hτT⟩).mono
                (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
              continuousWithinAt_const hlt
      have hτb := hBoundOn T u hu0' 0 τ le_rfl hτ0 (by linarith) hτT
        (fun s hs => hTrue s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbelow s hs))
        τ ⟨hτ0, le_rfl⟩
      have hτR : Rbound T ≤ ‖u τ‖ := hτS.2
      linarith
    -- Bariera dla t ≤ 0: ostatnia chwila σ = sup S wyjścia z kuli prowadzi do sprzeczności
    have hStayNeg : ∀ t ∈ Icc (-T) 0, ‖u t‖ < Rbound T := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := Icc (-T) 0 ∩ (fun t => ‖u t‖) ⁻¹' Ici (Rbound T)
      have hSne : S.Nonempty := by
        obtain ⟨t1, ht1, ht1R⟩ := hnot
        exact ⟨t1, ht1, ht1R⟩
      have hSbd : BddAbove S := ⟨0, fun _ ht => ht.1.2⟩
      have hSclosed : IsClosed S :=
        (hcontN.mono (Icc_subset_Icc le_rfl (by linarith))).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let σ := sSup S
      have hσS : σ ∈ S := hSclosed.csSup_mem hSne hSbd
      have hσ0 : σ ≤ 0 := hσS.1.2
      have hσT : -T ≤ σ := hσS.1.1
      have hbelow : ∀ s ∈ Icc σ 0, ‖u s‖ ≤ Rbound T := by
        have hlt : ∀ s ∈ Ioc σ 0, ‖u s‖ ≤ Rbound T := by
          intro s hs
          by_contra hgt
          push Not at hgt
          have : s ≤ σ := le_csSup hSbd ⟨⟨hσT.trans hs.1.le, hs.2⟩, hgt.le⟩
          linarith [hs.1]
        intro s hs
        rcases hs.1.lt_or_eq with hsσ | hsσ
        · exact hlt s ⟨hsσ, hs.2⟩
        · rw [← hsσ]
          rcases eq_or_lt_of_le hσ0 with h0 | h0
          · rw [h0]; linarith [hR0]
          · have hcl : σ ∈ closure (Ioc σ 0) := by
              rw [closure_Ioc h0.ne]; exact ⟨le_rfl, hσ0⟩
            exact ContinuousWithinAt.closure_le hcl
              ((hcontN σ ⟨hσT, by linarith⟩).mono
                (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩))
              continuousWithinAt_const hlt
      have hσb := hBoundOn T u hu0' σ 0 hσ0 le_rfl hσT hT.le
        (fun s hs => hTrue s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (hbelow s hs))
        σ ⟨le_rfl, hσ0⟩
      have hσR : Rbound T ≤ ‖u σ‖ := hσS.2
      linarith
    refine ⟨u, hu0', fun t ht => hTrue t ht ?_⟩
    rcases le_total 0 t with h0 | h0
    · exact (hStayPos t ⟨h0, ht.2⟩).le
    · exact (hStayNeg t ⟨ht.1, h0⟩).le
  -- 3. Sklejenie rozwiązań dla T = 1, 2, 3, ... w jedno globalne rozwiązanie na całym ℝ
  choose loc hloc0 hlocDeriv using fun (k : ℕ) => hExistsIcc ((k : ℝ) + 1) (by positivity)
  have hAgree (k l : ℕ) (t : ℝ) (htk : |t| ≤ (k : ℝ) + 1) (htl : |t| ≤ (l : ℝ) + 1) :
      loc k t = loc l t := by
    let T := min ((k : ℝ) + 1) ((l : ℝ) + 1)
    exact hUniqueIcc T (lt_min (by positivity) (by positivity)) (loc k) (loc l) (hloc0 k) (hloc0 l)
      (fun s hs => hlocDeriv k s ⟨(neg_le_neg (min_le_left _ _)).trans hs.1,
        hs.2.trans (min_le_left _ _)⟩)
      (fun s hs => hlocDeriv l s ⟨(neg_le_neg (min_le_right _ _)).trans hs.1,
        hs.2.trans (min_le_right _ _)⟩)
      t (abs_le.mp (le_min htk htl))
  let sol : ℝ → State n := fun t => loc (Nat.ceil |t|) t
  have hsolEq (k : ℕ) (t : ℝ) (ht : |t| ≤ (k : ℝ) + 1) : sol t = loc k t :=
    hAgree (Nat.ceil |t|) k t (by linarith [Nat.le_ceil |t|]) ht
  have hsol0 : sol 0 = x₀ := by
    rw [hsolEq 0 0 (by norm_num)]
    exact hloc0 0
  have hsolDeriv (t : ℝ) : HasDerivAt sol (speed m r q (sol t)) t := by
    let k : ℕ := Nat.ceil |t| + 1
    have hlt : |t| < (k : ℝ) + 1 := by
      dsimp only [k]; push_cast; linarith [Nat.le_ceil |t|]
    have hmem : Icc (-((k : ℝ) + 1)) ((k : ℝ) + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith [(abs_lt.mp hlt).1]) (by linarith [(abs_lt.mp hlt).2])
    have hev : sol =ᶠ[𝓝 t] loc k :=
      Filter.eventually_of_mem hmem fun s hs => hsolEq k s (abs_le.mpr hs)
    have hd := hlocDeriv k t (abs_le.mp hlt.le)
    rw [hsolEq k t hlt.le]
    exact hd.congr_of_eventuallyEq hev
  refine ⟨sol, ⟨hsol0, (hasDerivAt_speed_iff_dynamics m r q sol).mp hsolDeriv⟩, ?_⟩
  rintro sol' ⟨h0', hdyn'⟩
  have hDeriv' := (hasDerivAt_speed_iff_dynamics m r q sol').mpr hdyn'
  funext t
  exact hUniqueIcc (|t| + 1) (by positivity) sol' sol h0' hsol0
    (fun s _ => hDeriv' s) (fun s _ => hsolDeriv s) t
    (abs_le.mp (by linarith))

/-! ### 4. W pełni sprzężony świadek z niezerowym przepływem energii pole ↔ materia -/

def coupledInitPsi : DiracField n := fun _ => (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ)))
def coupledInitE : LinkArray n := fun a _ => if a = 2 then (1 : ℝ) else 0

/-- **W pełni sprzężony świadek z niezerowym przepływem energii pole ↔ materia:**
globalne rozwiązanie `DiracMaxwellDynamics` (dla `q = 1`, dowolnych `m, r : ℝ`) z:
- niezerowym prądem `diracWilsonCurrent = 1` wzdłuż osi 2,
- dodatnim chwilowym przepływem energii do materii `d/dt matterEnergy|_{t=0} = +|Sites n| > 0`,
- ujemnym chwilowym przepływem energii z pola `d/dt emEnergy|_{t=0} = -|Sites n| < 0`,
- ścisłym zachowaniem całkowitej energii `totalEnergy` i więzu Gaussa `gaussDW = 0` dla wszystkich `t : ℝ`. -/
theorem coupled_energy_exchange_witness (m r : ℝ) :
    ∃! sol : ℝ → State n,
      sol 0 = (coupledInitPsi (n := n), (0 : LinkArray n), coupledInitE (n := n)) ∧
      DiracMaxwellDynamics m r 1
        (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) ∧
      (∀ x : Sites n, diracWilsonCurrent r 1 (sol 0).2.1 (sol 0).1 2 x = 1) ∧
      HasDerivAt (fun s => matterEnergy m r 1 (sol s).2.1 (sol s).1) (Fintype.card (Sites n) : ℝ) 0 ∧
      HasDerivAt (fun s => emEnergy (sol s).2.1 (sol s).2.2) (-(Fintype.card (Sites n) : ℝ)) 0 ∧
      (0 < (Fintype.card (Sites n) : ℝ)) ∧
      (∀ t : ℝ, totalEnergy m r 1 (sol t).1 (sol t).2.1 (sol t).2.2 =
                totalEnergy m r 1 (sol 0).1 (sol 0).2.1 (sol 0).2.2) ∧
      (∀ t : ℝ, gaussDW 1 (fun _ => 1) (sol t).1 (sol t).2.2 = 0) := by
  obtain ⟨sol, ⟨h0, hdyn⟩, huniq⟩ :=
    diracMaxwell_global_well_posed (n := n) m r 1 coupledInitPsi 0 coupledInitE
  have hJ2 (x : Sites n) : diracWilsonCurrent r 1 (0 : LinkArray n) coupledInitPsi 2 x = 1 := by
    simp [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
      coupledInitPsi, gridLink_zero, pauli, linearStep, pairInner]
  have hPower :
      (1 : ℝ) * ∑ a : Fin 3, ∑ x : Sites n,
        coupledInitE (n := n) a x * diracWilsonCurrent r 1 0 coupledInitPsi a x =
      (Fintype.card (Sites n) : ℝ) := by
    rw [one_mul, Fin.sum_univ_three]
    have h0a : (∑ x : Sites n, coupledInitE (n := n) 0 x *
        diracWilsonCurrent r 1 0 coupledInitPsi 0 x) = 0 := by
      simp [coupledInitE]
    have h1a : (∑ x : Sites n, coupledInitE (n := n) 1 x *
        diracWilsonCurrent r 1 0 coupledInitPsi 1 x) = 0 := by
      simp [coupledInitE]
    have h2a : (∑ x : Sites n, coupledInitE (n := n) 2 x *
        diracWilsonCurrent r 1 0 coupledInitPsi 2 x) = (Fintype.card (Sites n) : ℝ) := by
      simp [coupledInitE, hJ2]
    rw [h0a, h1a, h2a]
    ring
  have hWork := matterEnergy_work m r 1
    (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) hdyn 0
  have hEM := emEnergy_rate m r 1
    (fun t => (sol t).1) (fun t => (sol t).2.1) (fun t => (sol t).2.2) hdyn 0
  have h0_1 : (sol 0).1 = coupledInitPsi := congrArg Prod.fst h0
  have h0_21 : (sol 0).2.1 = 0 := congrArg (fun p : State n => p.2.1) h0
  have h0_22 : (sol 0).2.2 = coupledInitE := congrArg (fun p : State n => p.2.2) h0
  rw [h0_1, h0_21, h0_22, hPower] at hWork hEM
  have hGauss0 : gaussDW 1 (fun _ => 1) (sol 0).1 (sol 0).2.2 = 0 := by
    rw [h0_1, h0_22]
    funext x
    unfold gaussDW divergence diff diracDensity coupledInitPsi coupledInitE normSq
    rw [Fin.sum_univ_three]
    simp
  refine ⟨sol, ⟨h0, hdyn, ?_, hWork, hEM, by exact_mod_cast Fintype.card_pos, ?_, ?_⟩, ?_⟩
  · intro x; rw [h0_1, h0_21]; exact hJ2 x
  · intro t
    exact totalEnergy_conserved m r 1
      (fun s => (sol s).1) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t 0
  · intro t
    exact (gaussDW_conserved m r 1 (fun _ => 1)
      (fun s => (sol s).1) (fun s => (sol s).2.1) (fun s => (sol s).2.2) hdyn t 0).trans hGauss0
  · rintro sol' ⟨h0', hdyn', _⟩
    exact huniq sol' ⟨h0', hdyn'⟩

/-! ### 5. Rozwiązalność więzu Gaussa dla danych Diraca -/

/-- Dla każdego neutralnego rozkładu gęstości 4-spinora Diraca–Wilsona względem tła `bg`
istnieje jednoznaczne pole elektryczne minimalnej energii spełniające więz Gaussa `gaussDW = 0`. -/
theorem dirac_neutral_gauss_solvable (q : ℝ) (bg : ScalarField n) (Ψ : DiracField n)
    (hNeut : ∑ x : Sites n, (diracDensity (Ψ x) - bg x) = 0) :
    ∃! E : LinkArray n,
      gaussDW q bg Ψ E = 0 ∧
      ∀ E' : LinkArray n, gaussDW q bg Ψ E' = 0 → linkEnergy E ≤ linkEnergy E' := by
  let f : ScalarField n := fun x => q * (diracDensity (Ψ x) - bg x)
  have hf : ∑ x : Sites n, f x = 0 := by
    unfold f
    rw [← Finset.mul_sum, hNeut, mul_zero]
  have hiff (E : LinkArray n) : gaussDW q bg Ψ E = 0 ↔ divergence E = f := by
    constructor
    · intro h
      funext x
      have hx := congrFun h x
      change divergence E x - f x = 0 at hx
      linarith
    · intro h
      funext x
      change divergence E x - f x = 0
      rw [h, sub_self]
  simpa only [hiff] using unique_minimum_energy_field f hf

end Lattice

#print axioms dirac_neutral_gauss_solvable
#print axioms maxwell_wave_witness
#print axioms diracWilsonCurrent_pointwise_bound
#print axioms apriori_bounds_on_Icc
#print axioms speed_contDiff
#print axioms diracMaxwell_global_well_posed
#print axioms coupled_energy_exchange_witness

end SeedCore.L4_DiracWilsonWellPosed

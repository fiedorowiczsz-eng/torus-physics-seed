import SeedCore.L5_DiscreteOpticalInvariants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# SeedCore.L5_OpticalStabilityAndRemainder — Stabilność CFL kroku `opticalYeeStep` (ostre `ω_max = 2√3 / n_min`), oscylacje energii, fala płaska oraz oszacowania całkowe `O((GM)²/b)` i `O((GM/b)²)`

Fala 20 — zamyka wszystkie trzy otwarte punkty wykonalne z §5.6(a), §5.6(b) i §5.6(c) raportu 69
(`69_RAPORT_FALA19_DISCRETE_OPTICAL_INVARIANTS.txt`), domykając całą warstwę optyki kratowej
Plebańskiego (Fale 16–20) przed weryfikacją raportu 67 (Etap 4B):

1. **Stabilność CFL i dokładny wzór na oscylacje energii dla `opticalYeeStep` (§5.6b, §5.3):**
   - `shadowEnergy_iter_exact`: `shadowEnergy` jest zachowana po `k` krokach `opticalYeeStep^[k]`.
   - `opticalEnergy_iter_oscillation`: dokładna tożsamość oscylacji energii w Bramce L5:
     `H(t_k) - H(0) = (dt² / 8) * (⟨E_k, opticalCurlB E_k⟩ - ⟨E_0, opticalCurlB E_0⟩)`.
   - `shadowEnergy_coercive_of_spectral_bound` i `opticalYeeStep_energy_stable_of_spectral_bound`:
     przy założeniu spektralnym `⟨E, C E⟩ ≤ ω_max² ⟨E, ne E⟩` oraz warunku CFL `(ω_max · dt / 2)² < 1`
     zachodzi dodatnia określoność `(1 - (ω_max · dt / 2)²) · H ≤ H̃ ≤ H` oraz jednostajna stabilność
     `H(step^[k] s) ≤ H(s) / (1 - (ω_max · dt / 2)²)` dla wszystkich `k : ℕ`.
   - `flux_sq_add_div_sq_eq_diff_sq`: dokładna 3D dyskretna tożsamość Hodge'a–Laplace'a
     `(1/2) ∑ (flux E)² + ∑ (div E)² = ∑ (E_a(x + e_b) - E_a(x))²`.
   - `optical_spectral_bound_of_nmin` i `opticalYeeStep_cfl_energy_stable`: ostra, bezwarunkowa
     stabilność na dowolnym 3-torusie `Sites n` i dowolnym niejednorodnym ośrodku `0 < n_min ≤ ne, np`
     pod ostrym warunkiem 3D CFL `3 · dt² < n_min²` (czyli `√3 |dt| < n_min`, bez transformaty Fouriera!).
2. **Jednolinijkowy wniosek dla fali płaskiej pod `opticalYeeStep^[k]` (§5.6c):**
   - `opticalYeeStep_planeCosMode_iter`: bezpośrednie połączenie `planeCosMode_eigenmode`
     z `opticalYeeStep_eigenmode_iter` w jednorodnym ośrodku `n₀ > 0`.
3. **Pełne oszacowania całkowe reszty dla opóźnienia Shapiro i kąta ugięcia (§5.6a, §5.2):**
   - `opticalIndex_hasDerivAt`: ścisła pochodna `d/dΦ [opticalIndex γ Φ] = -(1 + γ) / ((1 + 2 Φ)² · opticalIndex γ Φ)`.
   - `opticalIndex_deriv_sub_linear_abs_le`: dla `-1 ≤ γ` i `-(1/4) ≤ Φ ≤ 0`:
     `|opticalIndex'(γ, Φ) - (-(1 + γ))| ≤ 4 (1 + γ)(10 + 7 |γ|) |Φ|`.
   - `neg_deriv_fullOpticalIndex`: `-∂/∂b [opticalIndex γ (-GM / √(x² + b²))] = deflectionFullIntegrand γ GM b x`.
   - `shapiroFull_sub_weak_abs_le`: dla `-1 ≤ γ`, `0 ≤ GM`, `0 < b`, `4 GM ≤ b`, `0 ≤ L`:
     `|shapiroFullIntegral γ GM b L - shapiroIntegral γ GM b L| ≤ (1 + γ)(|3 - γ| + (1 + γ)/2) · π · GM² / b`.
   - `deflectionFull_sub_weak_abs_le`: dla `-1 ≤ γ`, `0 ≤ GM`, `0 < b`, `4 GM ≤ b`, `0 ≤ L`:
     `|deflectionFullIntegral γ GM b L - deflectionIntegral γ GM b L| ≤ 4 (1 + γ)(10 + 7 |γ|) · π · (GM / b)²`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_OpticalStabilityAndRemainder

open Real MeasureTheory intervalIntegral
open SeedCore L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonWellPosed
open SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_WeakFieldOpticsIntegrals
open SeedCore.L5_OpticalMaxwellLattice
open SeedCore.L5_DiscreteOpticalInvariants
open scoped BigOperators

/-! ### 1. Stabilność CFL i dokładne oscylacje energii kroku `opticalYeeStep` (§5.6b, §5.3) -/

section StabilityAndPlaneWave
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Zachowanie `shadowEnergy` po dowolnej liczbie `k` kroków `opticalYeeStep^[k]`. -/
theorem shadowEnergy_iter_exact (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hSymm : ∀ a b x, np a b x = np b a x)
    (s : LinkArray n × LinkArray n) (k : ℕ) :
    shadowEnergy dt ne np ((opticalYeeStep dt ne np)^[k] s).1 ((opticalYeeStep dt ne np)^[k] s).2 =
      shadowEnergy dt ne np s.1 s.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
        opticalYeeStep_shadowEnergy_exact dt hne hSymm ((opticalYeeStep dt ne np)^[k] s), ih]

/-- **Dokładny wzór na oscylacje zwykłej energii `opticalEnergy` w 4B (Bramka L5):**
`H(s_k) - H(s_0) = (dt² / 8) * (⟨E_k, opticalCurlB np E_k⟩ - ⟨E_0, opticalCurlB np E_0⟩)`. -/
theorem opticalEnergy_iter_oscillation (dt : ℝ) {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, ne a x ≠ 0) (hSymm : ∀ a b x, np a b x = np b a x)
    (s : LinkArray n × LinkArray n) (k : ℕ) :
    let sk := (opticalYeeStep dt ne np)^[k] s
    opticalEnergy ne np sk.1 sk.2 - opticalEnergy ne np s.1 s.2 =
      (dt ^ 2 / 8 : ℝ) *
        ((∑ a : Fin 3, ∑ x : Sites n, sk.2 a x * opticalCurlB np sk.2 a x) -
         (∑ a : Fin 3, ∑ x : Sites n, s.2 a x * opticalCurlB np s.2 a x)) := by
  intro sk
  have hcons := shadowEnergy_iter_exact dt hne hSymm s k
  rw [shadowEnergy_eq_opticalEnergy_sub_curl dt ne np hSymm sk.1 sk.2,
      shadowEnergy_eq_opticalEnergy_sub_curl dt ne np hSymm s.1 s.2] at hcons
  linear_combination hcons

/-- **Koercywność (dodatnia określoność) `shadowEnergy` pod warunkiem spektralnym CFL:**
jeśli `(1/2) ∑ (flux E)² / np ≤ ω_max² * ∑ ne E²` oraz `(ω_max * dt / 2)² < 1`, to
`(1 - (ω_max * dt / 2)²) * opticalEnergy ≤ shadowEnergy ≤ opticalEnergy`. -/
theorem shadowEnergy_coercive_of_spectral_bound (dt ω_max : ℝ)
    {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, 0 ≤ ne a x) (hnp : ∀ a b x, 0 ≤ np a b x)
    (A E : LinkArray n)
    (hSpec : (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
      ω_max ^ 2 * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2)) :
    (1 - (ω_max * dt / 2) ^ 2) * opticalEnergy ne np A E ≤ shadowEnergy dt ne np A E ∧
    shadowEnergy dt ne np A E ≤ opticalEnergy ne np A E := by
  have hB_nonneg : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A a b x) ^ 2 / np a b x :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      div_nonneg (sq_nonneg _) (hnp a b x)
  have hFE_nonneg : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun x _ =>
      div_nonneg (sq_nonneg _) (hnp a b x)
  have hE_nonneg : 0 ≤ ∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => mul_nonneg (hne a x) (sq_nonneg _)
  have hdt8 : 0 ≤ dt ^ 2 / 8 := by positivity
  refine ⟨?_, ?_⟩
  · unfold shadowEnergy opticalEnergy
    have hmul := mul_le_mul_of_nonneg_left hSpec hdt8
    have hB_drop : 0 ≤ (ω_max * dt / 2) ^ 2 *
        ((1 / 4 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux A a b x) ^ 2 / np a b x) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hB_nonneg)
    have hE_term : (dt ^ 2 / 8 : ℝ) * (ω_max ^ 2 * ∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2) =
        (ω_max * dt / 2) ^ 2 * ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2) := by
      ring
    linarith [hmul, hB_drop, hE_term, hE_nonneg]
  · unfold shadowEnergy
    have hsub : 0 ≤ (dt ^ 2 / 8 : ℝ) *
        ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) :=
      mul_nonneg hdt8 (mul_nonneg (by norm_num) hFE_nonneg)
    linarith

/-- **Jednostajna stabilność energetyczna `opticalYeeStep^[k]` pod warunkiem spektralnym CFL:**
dla każdego `k : ℕ`, `opticalEnergy(s_k) ≤ opticalEnergy(s_0) / (1 - (ω_max * dt / 2)²)`. -/
theorem opticalYeeStep_energy_stable_of_spectral_bound (dt ω_max : ℝ)
    {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, 0 < ne a x) (hnp : ∀ a b x, 0 ≤ np a b x)
    (hSymm : ∀ a b x, np a b x = np b a x)
    (hSpec : ∀ E : LinkArray n,
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
        ω_max ^ 2 * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2))
    (hCFL : (ω_max * dt / 2) ^ 2 < 1)
    (s : LinkArray n × LinkArray n) (k : ℕ) :
    let sk := (opticalYeeStep dt ne np)^[k] s
    opticalEnergy ne np sk.1 sk.2 ≤
      opticalEnergy ne np s.1 s.2 / (1 - (ω_max * dt / 2) ^ 2) := by
  intro sk
  have hpos : 0 < 1 - (ω_max * dt / 2) ^ 2 := by linarith
  have hlo := (shadowEnergy_coercive_of_spectral_bound dt ω_max
    (fun a x => (hne a x).le) hnp sk.1 sk.2 (hSpec sk.2)).1
  have hhi := (shadowEnergy_coercive_of_spectral_bound dt ω_max
    (fun a x => (hne a x).le) hnp s.1 s.2 (hSpec s.2)).2
  have hcons := shadowEnergy_iter_exact dt (fun a x => (hne a x).ne') hSymm s k
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

/-- **Dokładna 3D dyskretna tożsamość Hodge'a–Laplace'a na dowolnym 3-torusie `Sites n`:**
`(1/2) ∑_{a,b,x} (flux E a b x)² + ∑_x (divergence E x)² = ∑_{a,b,x} (E a (after b x) - E a x)²`. -/
theorem flux_sq_add_div_sq_eq_diff_sq (E : LinkArray n) :
    (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) +
      (∑ x : Sites n, (divergence E x) ^ 2) =
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (E a (after b x) - E a x) ^ 2 := by
  have hExp (a b : Fin 3) (x : Sites n) :
      (flux E a b x) ^ 2 =
        (E a (after b x) - E a x) ^ 2 + (E b (after a x) - E b x) ^ 2 -
        2 * ((E a (after b x) - E a x) * (E b (after a x) - E b x)) := by
    unfold flux; ring
  have hSum1 :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) =
      2 * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (E a (after b x) - E a x) ^ 2) -
      2 * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
        (E a (after b x) - E a x) * (E b (after a x) - E b x)) := by
    have hpt := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ =>
        Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hExp a b x
    have hswap :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (E b (after a x) - E b x) ^ 2) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (E a (after b x) - E a x) ^ 2 := by
      rw [Finset.sum_comm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
    rw [hpt, hswap]
    ring
  have hCross (a b : Fin 3) :
      (∑ x : Sites n, (E a (after b x) - E a x) * (E b (after a x) - E b x)) =
      ∑ x : Sites n, (E a x - E a (before a x)) * (E b x - E b (before b x)) := by
    have ht1 : (∑ x : Sites n, E a (after b x) * E b (after a x)) =
        ∑ x : Sites n, E a (before a x) * E b (before b x) := by
      let e : Sites n ≃ Sites n := (translation (n := n) b).symm.trans (translation (n := n) a).symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      change E a (after b (before a (before b x))) * E b (after a (before a (before b x))) = _
      rw [← before_comm a b x, after_before, before_comm a b x, after_before]
    have ht2 : (∑ x : Sites n, E a (after b x) * E b x) =
        ∑ x : Sites n, E a x * E b (before b x) := by
      rw [← Equiv.sum_comp (translation (n := n) b).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change E a (after b (before b x)) * E b (before b x) = _
      rw [after_before]
    have ht3 : (∑ x : Sites n, E a x * E b (after a x)) =
        ∑ x : Sites n, E a (before a x) * E b x := by
      rw [← Equiv.sum_comp (translation (n := n) a).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change E a (before a x) * E b (after a (before a x)) = _
      rw [after_before]
    have hL :
        (∑ x : Sites n, (E a (after b x) - E a x) * (E b (after a x) - E b x)) =
        (∑ x : Sites n, E a (after b x) * E b (after a x)) -
        (∑ x : Sites n, E a (after b x) * E b x) -
        (∑ x : Sites n, E a x * E b (after a x)) +
        (∑ x : Sites n, E a x * E b x) := by
      have hsub : ∀ x : Sites n,
          (E a (after b x) - E a x) * (E b (after a x) - E b x) =
          E a (after b x) * E b (after a x) - E a (after b x) * E b x -
          E a x * E b (after a x) + E a x * E b x := fun x => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hR :
        (∑ x : Sites n, (E a x - E a (before a x)) * (E b x - E b (before b x))) =
        (∑ x : Sites n, E a x * E b x) -
        (∑ x : Sites n, E a x * E b (before b x)) -
        (∑ x : Sites n, E a (before a x) * E b x) +
        (∑ x : Sites n, E a (before a x) * E b (before b x)) := by
      have hsub : ∀ x : Sites n,
          (E a x - E a (before a x)) * (E b x - E b (before b x)) =
          E a x * E b x - E a x * E b (before b x) -
          E a (before a x) * E b x + E a (before a x) * E b (before b x) := fun x => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hL, hR, ht1, ht2, ht3]
    ring
  have hDivSq :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
        (E a (after b x) - E a x) * (E b (after a x) - E b x)) =
      ∑ x : Sites n, (divergence E x) ^ 2 := by
    simp_rw [hCross]
    have hcomm1 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
          (E a x - E a (before a x)) * (E b x - E b (before b x))) =
        ∑ x : Sites n, ∑ a : Fin 3, ∑ b : Fin 3,
          (E a x - E a (before a x)) * (E b x - E b (before b x)) := by
      calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n,
              (E a x - E a (before a x)) * (E b x - E b (before b x)))
          = ∑ a : Fin 3, ∑ x : Sites n, ∑ b : Fin 3,
              (E a x - E a (before a x)) * (E b x - E b (before b x)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ x : Sites n, ∑ a : Fin 3, ∑ b : Fin 3,
              (E a x - E a (before a x)) * (E b x - E b (before b x)) := Finset.sum_comm
    rw [hcomm1]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold divergence diff
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  linarith [hSum1, hDivSq]

/-- **Ostre, bezwarunkowe ograniczenie spektralne 3D kraty Yee (`ω_max² = 12 / n_min²`):**
dla dowolnego niejednorodnego ośrodka spełniającego `0 < n_min ≤ ne, np` zachodzi
`(1/2) ∑ (flux E)² / np ≤ (12 / n_min²) * ∑ ne E²` (osiągalne dokładnie w narożniku `k = (π, π, π)`). -/
theorem optical_spectral_bound_of_nmin {n_min : ℝ} (hnmin : 0 < n_min)
    {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, n_min ≤ ne a x) (hnp : ∀ a b x, n_min ≤ np a b x) (E : LinkArray n) :
    (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
      (12 / n_min ^ 2) * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2) := by
  have hstep1 :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) / n_min := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) hnmin (hnp a b x)
  have hdiv_nonneg : 0 ≤ ∑ x : Sites n, (divergence E x) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hstep2 :
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) ≤
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (E a (after b x) - E a x) ^ 2 := by
    linarith [flux_sq_add_div_sq_eq_diff_sq E, hdiv_nonneg]
  have hdiff_le (a b : Fin 3) :
      (∑ x : Sites n, (E a (after b x) - E a x) ^ 2) ≤ 4 * ∑ x : Sites n, (E a x) ^ 2 := by
    have hpt (x : Sites n) : (E a (after b x) - E a x) ^ 2 ≤ 2 * (E a (after b x)) ^ 2 + 2 * (E a x) ^ 2 := by
      nlinarith [sq_nonneg (E a (after b x) + E a x)]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hsh : (∑ x : Sites n, (E a (after b x)) ^ 2) = ∑ x : Sites n, (E a x) ^ 2 :=
      Equiv.sum_comp (translation (n := n) b) (fun y => (E a y) ^ 2)
    linarith
  have hstep3 :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (E a (after b x) - E a x) ^ 2) ≤
      12 * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2 := by
    have h1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (E a (after b x) - E a x) ^ 2) ≤
        ∑ a : Fin 3, ∑ _b : Fin 3, (4 * ∑ x : Sites n, (E a x) ^ 2) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hdiff_le a b
    have h2 : (∑ a : Fin 3, ∑ _b : Fin 3, (4 * ∑ x : Sites n, (E a x) ^ 2)) =
        12 * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    linarith
  have hstep4 :
      n_min * (∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) ≤
      ∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    exact mul_le_mul_of_nonneg_right (hne a x) (sq_nonneg _)
  have hcomb1 :
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
      (12 / n_min) * (∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) := by
    have ha : (1 / 2 : ℝ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2 / np a b x) ≤
        ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) / n_min := by
      have hm := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa [mul_div_assoc] using hm
    have hb : ((1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ x : Sites n, (flux E a b x) ^ 2) / n_min ≤
        (12 * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) / n_min :=
      div_le_div_of_nonneg_right (le_trans hstep2 hstep3) hnmin.le
    simpa [mul_div_assoc, div_mul_eq_mul_div] using le_trans ha hb
  have hcomb2 :
      (12 / n_min) * (∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) ≤
      (12 / n_min ^ 2) * (∑ a : Fin 3, ∑ x : Sites n, ne a x * (E a x) ^ 2) := by
    have hcoeff : 0 ≤ 12 / n_min ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hstep4 hcoeff
    have heq : (12 / n_min ^ 2) * (n_min * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) =
        (12 / n_min) * ∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2 := by
      field_simp [hnmin.ne']
    linarith
  exact le_trans hcomb1 hcomb2

/-- **Bezwarunkowa stabilność CFL kroku `opticalYeeStep^[k]` na dowolnym 3-torusie `Sites n`:**
dla każdego niejednorodnego ośrodka `0 < n_min ≤ ne, np` i warunku 3D Yee CFL `3 * dt² < n_min²`
energia pola EM po dowolnej liczbie kroków `k : ℕ` jest jednostajnie ograniczona przez
`opticalEnergy(s_0) / (1 - 3 * dt² / n_min²)`. -/
theorem opticalYeeStep_cfl_energy_stable (dt : ℝ) {n_min : ℝ} (hnmin : 0 < n_min)
    {ne : LinkArray n} {np : PlaqWeight n}
    (hne : ∀ a x, n_min ≤ ne a x) (hnp : ∀ a b x, n_min ≤ np a b x)
    (hSymm : ∀ a b x, np a b x = np b a x)
    (hCFL : 3 * dt ^ 2 < n_min ^ 2)
    (s : LinkArray n × LinkArray n) (k : ℕ) :
    let sk := (opticalYeeStep dt ne np)^[k] s
    opticalEnergy ne np sk.1 sk.2 ≤
      opticalEnergy ne np s.1 s.2 / (1 - 3 * dt ^ 2 / n_min ^ 2) := by
  let ω_max : ℝ := Real.sqrt 12 / n_min
  have hω_sq : ω_max ^ 2 = 12 / n_min ^ 2 := by
    dsimp only [ω_max]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  have hCFL_eq : (ω_max * dt / 2) ^ 2 = 3 * dt ^ 2 / n_min ^ 2 := by
    have h1 : (ω_max * dt / 2) ^ 2 = ω_max ^ 2 * dt ^ 2 / 4 := by ring
    rw [h1, hω_sq]
    ring
  have hCFL' : (ω_max * dt / 2) ^ 2 < 1 := by
    rw [hCFL_eq]
    exact (div_lt_one (sq_pos_of_pos hnmin)).mpr hCFL
  have hst := opticalYeeStep_energy_stable_of_spectral_bound dt ω_max
    (fun a x => lt_of_lt_of_le hnmin (hne a x))
    (fun a b x => le_trans hnmin.le (hnp a b x))
    hSymm
    (fun E => by rw [hω_sq]; exact optical_spectral_bound_of_nmin hnmin hne hnp E)
    hCFL' s k
  simpa only [hCFL_eq] using hst

/-- **Jednolinijkowy wniosek (§5.6c): dokładna ewolucja fali płaskiej pod `opticalYeeStep^[k]`**
w jednorodnym ośrodku `n₀ > 0` z relacją dyspersji `sin(θ/2) = (waveOmega0 n mode / n₀) * dt / 2`. -/
theorem opticalYeeStep_planeCosMode_iter {n₀ : ℝ} (hn₀ : 0 < n₀) (dt θ : ℝ) (mode : ℤ)
    (hDisp : Real.sin (θ / 2) = (waveOmega0 n mode / n₀) * dt / 2)
    (hCos : Real.cos (θ / 2) ≠ 0) (k : ℕ) :
    let ω : ℝ := waveOmega0 n mode / n₀
    let α : ℝ := ω / Real.cos (θ / 2)
    (opticalYeeStep dt (fun _ _ => n₀) (fun _ _ _ => n₀))^[k]
        (planeCosMode (n := n) mode, (0 : LinkArray n)) =
      (fun a x => Real.cos ((k : ℝ) * θ) * planeCosMode (n := n) mode a x,
       fun a x => α * Real.sin ((k : ℝ) * θ) * planeCosMode (n := n) mode a x) :=
  opticalYeeStep_eigenmode_iter dt (waveOmega0 n mode / n₀) θ
    (fun _ _ => n₀) (fun _ _ _ => n₀) (planeCosMode (n := n) mode)
    (planeCosMode_eigenmode hn₀ mode) hDisp hCos k

end StabilityAndPlaneWave

/-! ### 2. Pełne oszacowania całkowe reszty dla opóźnienia Shapiro i kąta ugięcia (§5.6a, §5.2) -/

/-- Dokładna pochodna współczynnika załamania `opticalIndex γ` w dowolnym punkcie `Φ` z dziedziny
`0 < 1 + 2 Φ` i `0 < 1 - 2 γ Φ`: `opticalIndex'(γ, Φ) = -(1 + γ) / ((1 + 2 Φ)² · opticalIndex γ Φ)`. -/
theorem opticalIndex_hasDerivAt (γ : ℝ) {Φ : ℝ}
    (hden : 0 < 1 + 2 * Φ) (hnum : 0 < 1 - 2 * γ * Φ) :
    HasDerivAt (opticalIndex γ)
      (-(1 + γ) / ((1 + 2 * Φ) ^ 2 * opticalIndex γ Φ)) Φ := by
  have hn_d : HasDerivAt (fun s : ℝ => 1 - 2 * γ * s) (-(2 * γ)) Φ := by
    have h1 : HasDerivAt (fun s : ℝ => (2 * γ) * s) (2 * γ) Φ := by
      simpa using (hasDerivAt_id Φ).const_mul (2 * γ)
    have h2 := (hasDerivAt_const Φ (1 : ℝ)).sub h1
    refine h2.congr_deriv ?_
    ring
  have hd_d : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 Φ := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 Φ := by
      simpa using (hasDerivAt_id Φ).const_mul (2 : ℝ)
    have h2 := (hasDerivAt_const Φ (1 : ℝ)).add h1
    refine h2.congr_deriv ?_
    ring
  have hfrac_d : HasDerivAt (fun s : ℝ => (1 - 2 * γ * s) / (1 + 2 * s))
      (-(2 * (1 + γ)) / (1 + 2 * Φ) ^ 2) Φ := by
    have h1 := hn_d.div hd_d hden.ne'
    refine h1.congr_deriv ?_
    field_simp [hden.ne']
    ring
  have hfrac_pos : 0 < (1 - 2 * γ * Φ) / (1 + 2 * Φ) := div_pos hnum hden
  have hsqrt_d := hfrac_d.sqrt hfrac_pos.ne'
  unfold opticalIndex
  refine hsqrt_d.congr_deriv ?_
  have hspos : Real.sqrt ((1 - 2 * γ * Φ) / (1 + 2 * Φ)) ≠ 0 := (Real.sqrt_pos.mpr hfrac_pos).ne'
  field_simp [hden.ne', hspos]

/-- **Oszacowanie pochodnej reszty `|opticalIndex'(γ, Φ) - (-(1 + γ))| = O(|Φ|)`:**
dla `-1 ≤ γ` i `-(1/4) ≤ Φ ≤ 0` zachodzi:
`|-(1 + γ) / ((1 + 2 Φ)² · opticalIndex γ Φ) - (-(1 + γ))| ≤ 4 * (1 + γ) * (10 + 7 * |γ|) * |Φ|`. -/
theorem opticalIndex_deriv_sub_linear_abs_le {γ Φ : ℝ}
    (hγ : -1 ≤ γ) (hΦlo : -(1 / 4 : ℝ) ≤ Φ) (hΦle : Φ ≤ 0) :
    |(-(1 + γ) / ((1 + 2 * Φ) ^ 2 * opticalIndex γ Φ)) - (-(1 + γ))| ≤
      4 * (1 + γ) * (10 + 7 * |γ|) * |Φ| := by
  have h1g : 0 ≤ 1 + γ := by linarith
  have hden_ge : (1 / 2 : ℝ) ≤ 1 + 2 * Φ := by linarith
  have hden : 0 < 1 + 2 * Φ := by linarith
  have hnum_ge : 1 + 2 * Φ ≤ 1 - 2 * γ * Φ := by nlinarith
  have hnum : 0 < 1 - 2 * γ * Φ := by linarith
  have hfrac_ge : 1 ≤ (1 - 2 * γ * Φ) / (1 + 2 * Φ) := (one_le_div hden).mpr hnum_ge
  have hidx_ge : 1 ≤ opticalIndex γ Φ := by
    unfold opticalIndex
    have h := Real.sqrt_le_sqrt hfrac_ge
    rwa [Real.sqrt_one] at h
  let A : ℝ := (1 + 2 * Φ) ^ 2 * opticalIndex γ Φ
  have hA_ge : (1 / 4 : ℝ) ≤ A := by
    dsimp only [A]
    have hsq : (1 / 4 : ℝ) ≤ (1 + 2 * Φ) ^ 2 := by nlinarith
    nlinarith
  have hA_pos : 0 < A := by linarith
  have hA_sq : A ^ 2 = (1 + 2 * Φ) ^ 3 * (1 - 2 * γ * Φ) := by
    dsimp only [A, opticalIndex]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hnum.le hden.le)]
    field_simp [hden.ne']
  have hPoly :
      A ^ 2 - 1 = Φ * (6 - 2 * γ + (12 - 12 * γ) * Φ + (8 - 24 * γ) * Φ ^ 2 - 16 * γ * Φ ^ 3) := by
    rw [hA_sq]; ring
  have hdiff :
      (-(1 + γ) / A) - (-(1 + γ)) = (1 + γ) * (A ^ 2 - 1) / (A * (A + 1)) := by
    have hA1 : A + 1 ≠ 0 := by linarith
    field_simp [hA_pos.ne', hA1]
    ring
  have hAA1_ge : (1 / 4 : ℝ) ≤ A * (A + 1) := by nlinarith
  have hAA1_pos : 0 < A * (A + 1) := by linarith
  have hΦ_abs : |Φ| ≤ 1 / 4 := by
    rw [abs_of_nonpos hΦle]; linarith
  have hP_bd :
      |6 - 2 * γ + (12 - 12 * γ) * Φ + (8 - 24 * γ) * Φ ^ 2 - 16 * γ * Φ ^ 3| ≤
        10 + 7 * |γ| := by
    have t1 : |6 - 2 * γ| ≤ 6 + 2 * |γ| := by
      have h := abs_sub (6 : ℝ) (2 * γ)
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
      exact h
    have t2 : |(12 - 12 * γ) * Φ| ≤ 3 + 3 * |γ| := by
      rw [abs_mul]
      have h1 : |12 - 12 * γ| ≤ 12 + 12 * |γ| := by
        have h := abs_sub (12 : ℝ) (12 * γ)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)] at h
        exact h
      nlinarith [abs_nonneg (12 - 12 * γ), abs_nonneg Φ]
    have t3 : |(8 - 24 * γ) * Φ ^ 2| ≤ 1 / 2 + 3 / 2 * |γ| := by
      rw [abs_mul, abs_pow]
      have h1 : |8 - 24 * γ| ≤ 8 + 24 * |γ| := by
        have h := abs_sub (8 : ℝ) (24 * γ)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)] at h
        exact h
      have hsq : |Φ| ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg Φ]
      nlinarith [abs_nonneg (8 - 24 * γ), sq_nonneg |Φ|]
    have t4 : |16 * γ * Φ ^ 3| ≤ 1 / 4 * |γ| := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
      have hcb : |Φ| ^ 3 ≤ 1 / 64 := by
        have hsq : |Φ| ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg Φ]
        nlinarith [abs_nonneg Φ, sq_nonneg |Φ|]
      nlinarith [abs_nonneg γ]
    have htri1 := abs_sub (6 - 2 * γ + (12 - 12 * γ) * Φ + (8 - 24 * γ) * Φ ^ 2) (16 * γ * Φ ^ 3)
    have htri2 := abs_add_le (6 - 2 * γ + (12 - 12 * γ) * Φ) ((8 - 24 * γ) * Φ ^ 2)
    have htri3 := abs_add_le (6 - 2 * γ) ((12 - 12 * γ) * Φ)
    linarith [abs_nonneg γ]
  change |(-(1 + γ) / A) - (-(1 + γ))| ≤ _
  rw [hdiff, hPoly, abs_div, abs_of_pos hAA1_pos, abs_mul, abs_mul, abs_of_nonneg h1g]
  have hdiv_le :
      (1 + γ) * (|Φ| * |6 - 2 * γ + (12 - 12 * γ) * Φ + (8 - 24 * γ) * Φ ^ 2 - 16 * γ * Φ ^ 3|) / (A * (A + 1)) ≤
      4 * ((1 + γ) * (|Φ| * |6 - 2 * γ + (12 - 12 * γ) * Φ + (8 - 24 * γ) * Φ ^ 2 - 16 * γ * Φ ^ 3|)) := by
    rw [div_le_iff₀ hAA1_pos]
    nlinarith [mul_nonneg h1g (mul_nonneg (abs_nonneg Φ)
      (abs_nonneg (6 - 2 * γ + (12 - 12 * γ) * Φ + (8 - 24 * γ) * Φ ^ 2 - 16 * γ * Φ ^ 3)))]
  have hmul_le :
      4 * ((1 + γ) * (|Φ| * |6 - 2 * γ + (12 - 12 * γ) * Φ + (8 - 24 * γ) * Φ ^ 2 - 16 * γ * Φ ^ 3|)) ≤
      4 * (1 + γ) * (10 + 7 * |γ|) * |Φ| := by
    have h1 := mul_le_mul_of_nonneg_left hP_bd (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (1 + γ)) (abs_nonneg Φ))
    linarith
  exact le_trans hdiv_le hmul_le

/-- Pełna funkcja podcałkowa opóźnienia Shapiro z nieliniowego `opticalIndex γ (-GM / √(x² + b²)) - 1`. -/
def shapiroFullIntegrand (γ GM b x : ℝ) : ℝ :=
  opticalIndex γ (-GM / Real.sqrt (x ^ 2 + b ^ 2)) - 1

/-- Pełna całka opóźnienia Shapiro na odcinku `[-L, L]`. -/
def shapiroFullIntegral (γ GM b L : ℝ) : ℝ :=
  ∫ x in (-L)..L, shapiroFullIntegrand γ GM b x

/-- Pełna funkcja podcałkowa kąta ugięcia `-∂/∂b [opticalIndex γ (-GM / √(x² + b²))]`. -/
def deflectionFullIntegrand (γ GM b x : ℝ) : ℝ :=
  let r := Real.sqrt (x ^ 2 + b ^ 2)
  let Φ := -GM / r
  ((1 + γ) / ((1 + 2 * Φ) ^ 2 * opticalIndex γ Φ)) * (GM * b / r ^ 3)

/-- Pełna całka kąta ugięcia w przybliżeniu Borna na odcinku `[-L, L]`. -/
def deflectionFullIntegral (γ GM b L : ℝ) : ℝ :=
  ∫ x in (-L)..L, deflectionFullIntegrand γ GM b x

/-- Związek `deflectionFullIntegrand` z dokładną pochodną poprzeczną pełnego `opticalIndex`:
`-∂/∂b [opticalIndex γ (-GM / √(x² + b²))] = deflectionFullIntegrand γ GM b x`. -/
theorem neg_deriv_fullOpticalIndex (γ : ℝ) {GM b : ℝ}
    (hγ : -1 ≤ γ) (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) (x : ℝ) :
    HasDerivAt (fun s => -opticalIndex γ (-GM / Real.sqrt (x ^ 2 + s ^ 2)))
      (deflectionFullIntegrand γ GM b x) b := by
  have hrpos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrge : b ≤ Real.sqrt (x ^ 2 + b ^ 2) := by
    have h := Real.sqrt_le_sqrt (show b ^ 2 ≤ x ^ 2 + b ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hb.le] at h
  have hΦlo : -(1 / 4 : ℝ) ≤ -GM / Real.sqrt (x ^ 2 + b ^ 2) := by
    have h1 : GM / Real.sqrt (x ^ 2 + b ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ hrpos]; linarith
    rw [neg_div]; linarith
  have hΦle : -GM / Real.sqrt (x ^ 2 + b ^ 2) ≤ 0 := by
    have : 0 ≤ GM / Real.sqrt (x ^ 2 + b ^ 2) := div_nonneg hGM hrpos.le
    rw [neg_div]; linarith
  have hden : 0 < 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) := by linarith
  have hnum : 0 < 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) := by nlinarith
  have hinner : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * b) b := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * b ^ (2 - 1)) b := hasDerivAt_pow 2 b
    have h1 := hsq.const_add (x ^ 2)
    refine h1.congr_deriv ?_; ring
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (x ^ 2 + s ^ 2))
      ((2 * b) / (2 * Real.sqrt (x ^ 2 + b ^ 2))) b :=
    hinner.sqrt (by positivity)
  have hPhi : HasDerivAt (fun s : ℝ => -GM / Real.sqrt (x ^ 2 + s ^ 2))
      (GM * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) b := by
    have h1 := (hasDerivAt_const b (-GM)).div hsqrt hrpos.ne'
    refine h1.congr_deriv ?_
    field_simp [hrpos.ne']
    ring
  have hcomp := (opticalIndex_hasDerivAt γ hden hnum).comp b hPhi
  have hneg := hcomp.neg
  refine hneg.congr_deriv ?_
  unfold deflectionFullIntegrand
  ring

/-- Elementarna granica całki `∫_{-L}^L dx / (x² + b²) ≤ π / b` przez `Real.arctan` (`0 < b, 0 ≤ L`). -/
private lemma integral_inv_sq_add_sq_le {b L : ℝ} (hb : 0 < b) :
    (∫ x in (-L)..L, (x ^ 2 + b ^ 2)⁻¹) ≤ Real.pi / b := by
  have hprim (x : ℝ) : HasDerivAt (fun t : ℝ => b⁻¹ * Real.arctan (t / b)) ((x ^ 2 + b ^ 2)⁻¹) x := by
    have hdiv : HasDerivAt (fun t : ℝ => t / b) b⁻¹ x := by
      simpa using (hasDerivAt_id x).div_const b
    have hatan := (Real.hasDerivAt_arctan (x / b)).comp x hdiv
    have hmul := hatan.const_mul b⁻¹
    refine hmul.congr_deriv ?_
    have hpos : x ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [hb.ne', hpos]
    ring
  have hcont : Continuous (fun x : ℝ => (x ^ 2 + b ^ 2)⁻¹) :=
    ((continuous_pow 2).add continuous_const).inv₀ fun x => (show x ^ 2 + b ^ 2 ≠ 0 by positivity)
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2 + b ^ 2)⁻¹) volume (-L) L :=
    hcont.intervalIntegrable (-L) L
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hprim x) hint]
  have hneg : Real.arctan (-L / b) = -Real.arctan (L / b) := by
    rw [neg_div, Real.arctan_neg]
  rw [hneg]
  have hlt : Real.arctan (L / b) < Real.pi / 2 := Real.arctan_lt_pi_div_two (L / b)
  have hcalc : b⁻¹ * Real.arctan (L / b) - b⁻¹ * (-Real.arctan (L / b)) = 2 * Real.arctan (L / b) / b := by
    field_simp [hb.ne']; ring
  rw [hcalc]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

/-- **Oszacowanie całkowe reszty opóźnienia Shapiro `|Δt_pełne - Δt_weak| = O((GM)² / b)` (§5.6a):**
dla `-1 ≤ γ`, `0 ≤ GM`, `0 < b`, `4 * GM ≤ b` (tj. `r ≥ 4 GM` wzdłuż całego promienia) oraz `0 ≤ L`:
`|shapiroFullIntegral γ GM b L - shapiroIntegral γ GM b L| ≤ (1 + γ)(|3 - γ| + (1 + γ)/2) · π · GM² / b`. -/
theorem shapiroFull_sub_weak_abs_le {γ GM b L : ℝ}
    (hγ : -1 ≤ γ) (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) (hL : 0 ≤ L) :
    |shapiroFullIntegral γ GM b L - shapiroIntegral γ GM b L| ≤
      (1 + γ) * (|3 - γ| + (1 + γ) / 2) * Real.pi * GM ^ 2 / b := by
  let C : ℝ := (1 + γ) * (|3 - γ| + (1 + γ) / 2)
  have hC : 0 ≤ C := mul_nonneg (by linarith) (by linarith [abs_nonneg (3 - γ)])
  have hPhi_range (x : ℝ) :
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
  have hcont_full : Continuous (shapiroFullIntegrand γ GM b) := by
    unfold shapiroFullIntegrand opticalIndex
    have hrad : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + b ^ 2)) :=
      ((continuous_pow 2).add continuous_const).sqrt
    have hphi : Continuous (fun x : ℝ => -GM / Real.sqrt (x ^ 2 + b ^ 2)) :=
      continuous_const.div hrad fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum : Continuous (fun x : ℝ => 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.sub (continuous_const.mul hphi)
    have hden : Continuous (fun x : ℝ => 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.add (continuous_const.mul hphi)
    exact ((hnum.div hden fun x => by linarith [(hPhi_range x).1]).sqrt).sub continuous_const
  have hcont_weak : Continuous (shapiroIntegrand γ GM b) := by
    unfold shapiroIntegrand
    exact continuous_const.div (((continuous_pow 2).add continuous_const).sqrt)
      fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_dom : Continuous (fun x : ℝ => C * GM ^ 2 * (x ^ 2 + b ^ 2)⁻¹) :=
    continuous_const.mul (((continuous_pow 2).add continuous_const).inv₀
      fun x => (show x ^ 2 + b ^ 2 ≠ 0 by positivity))
  have hpt (x : ℝ) :
      |shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x| ≤
        C * GM ^ 2 * (x ^ 2 + b ^ 2)⁻¹ := by
    have hbd := opticalIndex_sub_linear_abs_le hγ (hPhi_range x).1 (hPhi_range x).2
    have hlhs : shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x =
        opticalIndex γ (-GM / Real.sqrt (x ^ 2 + b ^ 2)) -
          (1 - (1 + γ) * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) := by
      unfold shapiroFullIntegrand shapiroIntegrand; ring
    have hsq : (-GM / Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = GM ^ 2 * (x ^ 2 + b ^ 2)⁻¹ := by
      rw [div_pow, neg_sq, Real.sq_sqrt (by positivity), div_eq_mul_inv]
    rw [hlhs]
    simpa only [C, hsq, mul_assoc] using hbd
  unfold shapiroFullIntegral shapiroIntegral
  rw [← intervalIntegral.integral_sub (hcont_full.intervalIntegrable (-L) L)
        (hcont_weak.intervalIntegrable (-L) L)]
  have hle_L : -L ≤ L := by linarith
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle_L (f := fun x =>
    shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hle_L
    ((hcont_full.sub hcont_weak).abs.intervalIntegrable (-L) L)
    (hcont_dom.intervalIntegrable (-L) L)
    (fun x _ => hpt x)
  have h3 : (∫ x in (-L)..L, C * GM ^ 2 * (x ^ 2 + b ^ 2)⁻¹) =
      C * GM ^ 2 * (∫ x in (-L)..L, (x ^ 2 + b ^ 2)⁻¹) :=
    intervalIntegral.integral_const_mul _ _
  have h4 := mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le (L := L) hb)
    (mul_nonneg hC (sq_nonneg GM))
  have h5 : C * GM ^ 2 * (Real.pi / b) = C * Real.pi * GM ^ 2 / b := by ring
  have hle1 : |∫ x in (-L)..L, (shapiroFullIntegrand γ GM b x - shapiroIntegrand γ GM b x)| ≤
      C * GM ^ 2 * (∫ x in (-L)..L, (x ^ 2 + b ^ 2)⁻¹) := by
    rw [← h3]; exact le_trans h1 h2
  have hle2 : C * GM ^ 2 * (∫ x in (-L)..L, (x ^ 2 + b ^ 2)⁻¹) ≤ C * Real.pi * GM ^ 2 / b := by
    rw [← h5]; exact h4
  exact le_trans hle1 hle2

/-- **Oszacowanie całkowe reszty kąta ugięcia `|θ_pełne - θ_weak| = O((GM / b)²)` (§5.6a):**
dla `-1 ≤ γ`, `0 ≤ GM`, `0 < b`, `4 * GM ≤ b` oraz `0 ≤ L`:
`|deflectionFullIntegral γ GM b L - deflectionIntegral γ GM b L| ≤ 4 (1 + γ)(10 + 7 |γ|) · π · (GM / b)²`. -/
theorem deflectionFull_sub_weak_abs_le {γ GM b L : ℝ}
    (hγ : -1 ≤ γ) (hGM : 0 ≤ GM) (hb : 0 < b) (hWeak : 4 * GM ≤ b) (hL : 0 ≤ L) :
    |deflectionFullIntegral γ GM b L - deflectionIntegral γ GM b L| ≤
      4 * (1 + γ) * (10 + 7 * |γ|) * Real.pi * (GM / b) ^ 2 := by
  let C : ℝ := 4 * (1 + γ) * (10 + 7 * |γ|)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith [abs_nonneg γ])
  have hPhi_range (x : ℝ) :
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
  have hcont_full : Continuous (deflectionFullIntegrand γ GM b) := by
    unfold deflectionFullIntegrand opticalIndex
    have hrad : Continuous (fun x : ℝ => Real.sqrt (x ^ 2 + b ^ 2)) :=
      ((continuous_pow 2).add continuous_const).sqrt
    have hphi : Continuous (fun x : ℝ => -GM / Real.sqrt (x ^ 2 + b ^ 2)) :=
      continuous_const.div hrad fun x => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hnum : Continuous (fun x : ℝ => 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.sub (continuous_const.mul hphi)
    have hden : Continuous (fun x : ℝ => 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) :=
      continuous_const.add (continuous_const.mul hphi)
    have hidx : Continuous (fun x : ℝ => Real.sqrt ((1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) /
        (1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))))) :=
      (hnum.div hden fun x => by linarith [(hPhi_range x).1]).sqrt
    have hidx_pos (x : ℝ) :
        0 < Real.sqrt ((1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) /
          (1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)))) := by
      have h1 : 0 < 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) := by linarith [(hPhi_range x).1]
      have h2 : 0 < 1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) := by nlinarith [(hPhi_range x).1, (hPhi_range x).2]
      exact Real.sqrt_pos.mpr (div_pos h2 h1)
    have hfac1 : Continuous (fun x : ℝ => (1 + γ) /
        ((1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) ^ 2 *
          Real.sqrt ((1 - 2 * γ * (-GM / Real.sqrt (x ^ 2 + b ^ 2))) /
            (1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)))))) :=
      continuous_const.div ((hden.pow 2).mul hidx) fun x =>
        mul_ne_zero (pow_ne_zero 2 (show (0 : ℝ) < 1 + 2 * (-GM / Real.sqrt (x ^ 2 + b ^ 2)) by
          linarith [(hPhi_range x).1]).ne') (hidx_pos x).ne'
    have hfac2 : Continuous (fun x : ℝ => GM * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) :=
      continuous_const.div (hrad.pow 3) fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hfac1.mul hfac2
  have hcont_weak : Continuous (deflectionIntegrand γ GM b) := by
    unfold deflectionIntegrand
    exact continuous_const.div ((((continuous_pow 2).add continuous_const).sqrt).pow 3)
      fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_dom : Continuous (fun x : ℝ => (C * GM ^ 2 / b) * (x ^ 2 + b ^ 2)⁻¹) :=
    continuous_const.mul (((continuous_pow 2).add continuous_const).inv₀
      fun x => (show x ^ 2 + b ^ 2 ≠ 0 by positivity))
  have hpt (x : ℝ) :
      |deflectionFullIntegrand γ GM b x - deflectionIntegrand γ GM b x| ≤
        (C * GM ^ 2 / b) * (x ^ 2 + b ^ 2)⁻¹ := by
    let r : ℝ := Real.sqrt (x ^ 2 + b ^ 2)
    let Φ : ℝ := -GM / r
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hbd := opticalIndex_deriv_sub_linear_abs_le hγ (hPhi_range x).1 (hPhi_range x).2
    have hfac_eq :
        deflectionFullIntegrand γ GM b x - deflectionIntegrand γ GM b x =
        -(((-(1 + γ) / ((1 + 2 * Φ) ^ 2 * opticalIndex γ Φ)) - (-(1 + γ))) * (GM * b / r ^ 3)) := by
      unfold deflectionFullIntegrand deflectionIntegrand
      dsimp only [r, Φ]
      ring
    have hGMb : 0 ≤ GM * b / r ^ 3 := div_nonneg (mul_nonneg hGM hb.le) (pow_pos hrpos 3).le
    rw [hfac_eq, abs_neg, abs_mul, abs_of_nonneg hGMb]
    have hmul := mul_le_mul_of_nonneg_right hbd hGMb
    have hΦabs : |Φ| = GM / r := by
      dsimp only [Φ]
      rw [abs_of_nonpos (hPhi_range x).2]
      ring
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
    have hmul' : |(-(1 + γ) / ((1 + 2 * Φ) ^ 2 * opticalIndex γ Φ)) - (-(1 + γ))| * (GM * b / r ^ 3) ≤
        C * |Φ| * (GM * b / r ^ 3) := hmul
    rw [hsimp] at hmul'
    exact le_trans hmul' hfinal
  unfold deflectionFullIntegral deflectionIntegral
  rw [← intervalIntegral.integral_sub (hcont_full.intervalIntegrable (-L) L)
        (hcont_weak.intervalIntegrable (-L) L)]
  have hle_L : -L ≤ L := by linarith
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle_L (f := fun x =>
    deflectionFullIntegrand γ GM b x - deflectionIntegrand γ GM b x)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hle_L
    ((hcont_full.sub hcont_weak).abs.intervalIntegrable (-L) L)
    (hcont_dom.intervalIntegrable (-L) L)
    (fun x _ => hpt x)
  have h3 : (∫ x in (-L)..L, (C * GM ^ 2 / b) * (x ^ 2 + b ^ 2)⁻¹) =
      (C * GM ^ 2 / b) * (∫ x in (-L)..L, (x ^ 2 + b ^ 2)⁻¹) :=
    intervalIntegral.integral_const_mul _ _
  have h4 := mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le (L := L) hb)
    (div_nonneg (mul_nonneg hC (sq_nonneg GM)) hb.le)
  have h5 : (C * GM ^ 2 / b) * (Real.pi / b) = C * Real.pi * (GM / b) ^ 2 := by
    field_simp [hb.ne']
  have hle1 : |∫ x in (-L)..L, (deflectionFullIntegrand γ GM b x - deflectionIntegrand γ GM b x)| ≤
      (C * GM ^ 2 / b) * (∫ x in (-L)..L, (x ^ 2 + b ^ 2)⁻¹) := by
    rw [← h3]; exact le_trans h1 h2
  have hle2 : (C * GM ^ 2 / b) * (∫ x in (-L)..L, (x ^ 2 + b ^ 2)⁻¹) ≤ C * Real.pi * (GM / b) ^ 2 := by
    rw [← h5]; exact h4
  exact le_trans hle1 hle2

#print axioms shadowEnergy_iter_exact
#print axioms opticalEnergy_iter_oscillation
#print axioms shadowEnergy_coercive_of_spectral_bound
#print axioms opticalYeeStep_energy_stable_of_spectral_bound
#print axioms flux_sq_add_div_sq_eq_diff_sq
#print axioms optical_spectral_bound_of_nmin
#print axioms opticalYeeStep_cfl_energy_stable
#print axioms opticalYeeStep_planeCosMode_iter
#print axioms opticalIndex_hasDerivAt
#print axioms opticalIndex_deriv_sub_linear_abs_le
#print axioms neg_deriv_fullOpticalIndex
#print axioms shapiroFull_sub_weak_abs_le
#print axioms deflectionFull_sub_weak_abs_le

end SeedCore.L5_OpticalStabilityAndRemainder

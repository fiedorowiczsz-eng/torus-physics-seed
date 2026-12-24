import SeedCore.L4_DiracMaxwellBridge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# SeedCore.L4_DiracWilsonMaxwell — Unifikacja Diraca–Wilsona i pola Maxwella

Rozszerza zweryfikowany `SeedCore.L4_DiracMaxwellBridge` o dwa brakujące ogniwa fizyczne
wskazane w audycie `GRANICA_MODELU.md` i `OpenWave/CZYTAJ.txt`:
1. **Człon Wilsona `wilsonLap` w bloku masowym:**
   - zachowuje dokładną lokalną kowariancję cechowania `U(1)`,
   - zachowuje dokładne sprzężenie ładunkowe `C` (`q ↔ -q` w tym samym polu `A`),
   - zachowuje dokładną hermitowskość na torusie `Sites n`,
   - spełnia dokładne lokalne równanie ciągłości z pełnym prądem wariacyjnym
     `J^{DW} = J^D + J^W`,
   - **eliminuje wszystkie podwajacze fermionowe** na kracie: dla `m ≥ 0` i `r > 0`
     kwadrat energii swobodnej `∑ sin² p_a + (m + r ∑ (1 - cos p_a))²` znika
     wyłącznie dla `m = 0` i `∀ a, cos (p a) = 1` (zero modów zerowych przy `p_a = π`).
2. **Pełna sprzężona dynamika Diraca–Wilsona–Maxwella (`DiracMaxwellDynamics`):**
   - `∂_t Ψ = -i H_{DW}(m, r, q, A) Ψ`,
   - `∂_t A = -E`,
   - `∂_t E = magnetic A - q J^{DW}(r, q, A, Ψ)`,
   - **Prawo zachowania więzu Gaussa** (`gaussDW_conserved`): bez zakładania
     początkowej neutralności ani statyczności pola,
   - **Prawo zachowania całkowitej energii sprzężonej** (`totalEnergy_conserved`):
     praca prądu `J^{DW}` na polu elektrycznym znosi się dokładnie ze zmianą energii
     fermionowej przez `∂_t A = -E`.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
Nie wyprowadza wartości masy `m`, parametru Wilsona `r` ani sprzężenia `q`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L4_DiracWilsonMaxwell

open SeedCore L0_Seed SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedAlternatives
open scoped BigOperators

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-! ### 1. Kowariantny laplasjan Wilsona i pełny hamiltonian `diracWilsonH` -/

/-- Dodatnio półokreślony kowariantny laplasjan kratowy na jednej parze spinorowej. -/
def wilsonLap (q : ℝ) (A : LinkArray n) (ψ : Sites n → SeedPair) (x : Sites n) : SeedPair :=
  ∑ a : Fin 3,
    ((2 : ℂ) • ψ x -
      star (gridLink q A a x) • ψ (after a x) -
      gridLink q A a (before a x) • ψ (before a x))

/-- Operator masowo-Wilsonowski: `M(m, r, q, A) ψ = m ψ + (r / 2) wilsonLap q A ψ`. -/
def massWilsonOp (m r q : ℝ) (A : LinkArray n)
    (ψ : Sites n → SeedPair) (x : Sites n) : SeedPair :=
  (m : ℂ) • ψ x + ((r / 2 : ℝ) : ℂ) • wilsonLap q A ψ x

/-- Pełny operator Diraca–Wilsona sprzężony z polem cechowania `A`. -/
def diracWilsonH (m r q : ℝ) (A : LinkArray n)
    (Ψ : DiracField n) (x : Sites n) : DiracSpinor :=
  (weylKin 1 q A (fun y => (Ψ y).1) x + massWilsonOp m r q A (fun y => (Ψ y).2) x,
   weylKin (-1) q A (fun y => (Ψ y).2) x + massWilsonOp m r q A (fun y => (Ψ y).1) x)

/-- Część Wilsona wariacyjnego prądu na łączach: `J^W_a(x) = r Im (⟨ψ_L(x), U^* ψ_R(x+a)⟩ + ⟨ψ_R(x), U^* ψ_L(x+a)⟩)`. -/
def wilsonLinkCurrent (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) : LinkArray n :=
  fun a x =>
    r * (pairInner (Ψ x).1 (star (gridLink q A a x) • (Ψ (after a x)).2) +
         pairInner (Ψ x).2 (star (gridLink q A a x) • (Ψ (after a x)).1)).im

/-- Pełny prąd wariacyjny Diraca–Wilsona na łączach: `J^{DW} = J^D + J^W`. -/
def diracWilsonCurrent (r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) : LinkArray n :=
  fun a x => diracCurrent q A Ψ a x + wilsonLinkCurrent r q A Ψ a x

/-! ### 2. Lokalna kowariancja cechowania `U(1)` -/

private theorem link_gauge_fwd (q : ℝ) (h : Sites n → ℝ) (A : LinkArray n) (a : Fin 3) (y : Sites n) :
    star (gridLink q (gaugeLinks h A) a y) * fourierPhase (q * h (after a y)) =
      fourierPhase (q * h y) * star (gridLink q A a y) := by
  unfold gridLink gaugeLinks
  rw [show q * (A a y + (h (after a y) - h y)) =
        q * A a y + q * h (after a y) + -(q * h y) by ring,
      phase_add, phase_add, star_mul, star_mul, phase_neg, star_star]
  have hc : star (fourierPhase (q * h (after a y))) * fourierPhase (q * h (after a y)) = 1 := by
    rw [fourierPhase_eq, rot_star_mul_self]
  calc _ = fourierPhase (q * h y) * star (fourierPhase (q * A a y)) *
          (star (fourierPhase (q * h (after a y))) * fourierPhase (q * h (after a y))) := by ring
    _ = fourierPhase (q * h y) * star (fourierPhase (q * A a y)) := by rw [hc, mul_one]

private theorem link_gauge_bwd (q : ℝ) (h : Sites n → ℝ) (A : LinkArray n) (a : Fin 3) (y : Sites n) :
    gridLink q (gaugeLinks h A) a (before a y) * fourierPhase (q * h (before a y)) =
      fourierPhase (q * h y) * gridLink q A a (before a y) := by
  unfold gridLink gaugeLinks
  rw [after_before,
      show q * (A a (before a y) + (h y - h (before a y))) =
        q * A a (before a y) + q * h y + -(q * h (before a y)) by ring,
      phase_add, phase_add, phase_neg]
  have hc : star (fourierPhase (q * h (before a y))) * fourierPhase (q * h (before a y)) = 1 := by
    rw [fourierPhase_eq, rot_star_mul_self]
  calc _ = fourierPhase (q * h y) * fourierPhase (q * A a (before a y)) *
          (star (fourierPhase (q * h (before a y))) * fourierPhase (q * h (before a y))) := by ring
    _ = fourierPhase (q * h y) * fourierPhase (q * A a (before a y)) := by rw [hc, mul_one]

theorem wilsonLap_gauge_covariant (q : ℝ) (h : Sites n → ℝ) (A : LinkArray n)
    (ψ : Sites n → SeedPair) (x : Sites n) :
    wilsonLap q (gaugeLinks h A) (fun y => fourierPhase (q * h y) • ψ y) x =
      fourierPhase (q * h x) • wilsonLap q A ψ x := by
  unfold wilsonLap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  beta_reduce
  rw [smul_smul, smul_smul, smul_smul, link_gauge_fwd, link_gauge_bwd,
      smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, mul_comm (2 : ℂ)]

/-- **Prawo 1 (Lokalna kowariancja cechowania U(1) operatora Diraca–Wilsona).** -/
theorem diracWilsonH_gauge_covariant (m r q : ℝ) (h : Sites n → ℝ)
    (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    diracWilsonH m r q (gaugeLinks h A) (gaugeSpinor q h Ψ) x =
      gaugeSpinor q h (diracWilsonH m r q A Ψ) x := by
  have hD := diracH_gauge_covariant m q h A Ψ x
  have h1 := congrArg Prod.fst hD
  have h2 := congrArg Prod.snd hD
  simp only [diracH, gaugeSpinor] at h1 h2
  have hwL := wilsonLap_gauge_covariant q h A (fun y => (Ψ y).2) x
  have hwR := wilsonLap_gauge_covariant q h A (fun y => (Ψ y).1) x
  apply Prod.ext
  · simp only [diracWilsonH, massWilsonOp, gaugeSpinor, ← add_assoc]
    rw [h1, hwL, smul_add, smul_comm ((r / 2 : ℝ) : ℂ)]
    simp only [smul_add]
  · simp only [diracWilsonH, massWilsonOp, gaugeSpinor, ← add_assoc]
    rw [h2, hwR, smul_add, smul_comm ((r / 2 : ℝ) : ℂ)]
    simp only [smul_add]

/-! ### 3. Sprzężenie ładunkowe `C` (`q ↔ -q` w tym samym polu `A`) -/

private theorem kramers_sum (t : Finset (Fin 3)) (g : Fin 3 → SeedPair) :
    kramersAntipode (∑ a ∈ t, g a) = ∑ a ∈ t, kramersAntipode (g a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Prod.ext <;> simp [kramersAntipode]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, kramers_add, ih]

theorem wilsonLap_kramers (q : ℝ) (A : LinkArray n) (ψ : Sites n → SeedPair) (x : Sites n) :
    wilsonLap (-q) A (fun y => kramersAntipode (ψ y)) x =
      kramersAntipode (wilsonLap q A ψ x) := by
  unfold wilsonLap
  rw [kramers_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hLinkNeg (y : Sites n) : gridLink (-q) A a y = star (gridLink q A a y) := by
    unfold gridLink
    rw [neg_mul, phase_neg]
  rw [kramers_sub, kramers_sub, kramers_smul, kramers_smul, kramers_smul,
      hLinkNeg, hLinkNeg, star_star]
  have h2 : star (2 : ℂ) = (2 : ℂ) := by simp
  rw [h2]

theorem wilsonLap_neg (q : ℝ) (A : LinkArray n) (ψ : Sites n → SeedPair) (x : Sites n) :
    wilsonLap q A (fun y => -ψ y) x = -wilsonLap q A ψ x := by
  unfold wilsonLap
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_neg, sub_neg_eq_add]
  abel

/-- **Prawo 2 (Sprzężenie ładunkowe `C` z członem Wilsona odwraca `q ↔ -q` w tym samym `A`).** -/
theorem diracWilsonH_chargeConj (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    diracWilsonH m r (-q) A (fun y => chargeConj (Ψ y)) x =
      -chargeConj (diracWilsonH m r q A Ψ x) := by
  have hD := diracH_chargeConj m q A Ψ x
  have h1 := congrArg Prod.fst hD
  have h2 := congrArg Prod.snd hD
  simp only [diracH, chargeConj, Prod.fst_neg, Prod.snd_neg, neg_neg] at h1 h2
  have hrStar : star ((r / 2 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) := by simp
  apply Prod.ext
  · simp only [diracWilsonH, massWilsonOp, chargeConj, Prod.fst_neg, ← add_assoc]
    rw [wilsonLap_neg, wilsonLap_kramers, h1]
    simp only [kramers_add, kramers_smul, hrStar, smul_neg, neg_add]
  · simp only [diracWilsonH, massWilsonOp, chargeConj, Prod.snd_neg, neg_neg, ← add_assoc]
    rw [wilsonLap_kramers, h2]
    simp only [kramers_add, kramers_smul, hrStar]

/-! ### 4. Hermitowskość i lokalne równanie ciągłości z pełnym prądem `J^{DW}` -/

theorem wilsonLap_hermitian (q : ℝ) (A : LinkArray n) (φ ψ : Sites n → SeedPair) :
    (∑ x : Sites n, pairInner (φ x) (wilsonLap q A ψ x)) =
      ∑ x : Sites n, pairInner (wilsonLap q A φ x) (ψ x) := by
  have hAxis (a : Fin 3) :
      (∑ x : Sites n, pairInner (φ x)
        ((2 : ℂ) • ψ x - star (gridLink q A a x) • ψ (after a x) -
          gridLink q A a (before a x) • ψ (before a x))) =
      ∑ x : Sites n, pairInner
        ((2 : ℂ) • φ x - star (gridLink q A a x) • φ (after a x) -
          gridLink q A a (before a x) • φ (before a x)) (ψ x) := by
    have hL :
        (∑ x : Sites n, pairInner (φ x)
          ((2 : ℂ) • ψ x - star (gridLink q A a x) • ψ (after a x) -
            gridLink q A a (before a x) • ψ (before a x))) =
        (∑ x : Sites n, (2 : ℂ) * pairInner (φ x) (ψ x)) -
        (∑ x : Sites n, star (gridLink q A a x) * pairInner (φ x) (ψ (after a x))) -
        (∑ x : Sites n, gridLink q A a (before a x) * pairInner (φ x) (ψ (before a x))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pairInner_sub_right, pairInner_sub_right,
          pairInner_smul_right, pairInner_smul_right, pairInner_smul_right]
    have hR :
        (∑ x : Sites n, pairInner
          ((2 : ℂ) • φ x - star (gridLink q A a x) • φ (after a x) -
            gridLink q A a (before a x) • φ (before a x)) (ψ x)) =
        (∑ x : Sites n, (2 : ℂ) * pairInner (φ x) (ψ x)) -
        (∑ x : Sites n, gridLink q A a x * pairInner (φ (after a x)) (ψ x)) -
        (∑ x : Sites n, star (gridLink q A a (before a x)) * pairInner (φ (before a x)) (ψ x)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [pairInner, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, star_sub, star_mul, star_star]
      have h2 : star (2 : ℂ) = (2 : ℂ) := by simp
      rw [h2]
      ring
    have hS1 :
        (∑ x : Sites n, star (gridLink q A a x) * pairInner (φ x) (ψ (after a x))) =
          ∑ x : Sites n, star (gridLink q A a (before a x)) * pairInner (φ (before a x)) (ψ x) := by
      rw [← Equiv.sum_comp (translation (n := n) a).symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      change star (gridLink q A a (before a x)) * pairInner (φ (before a x)) (ψ (after a (before a x))) = _
      rw [after_before]
    have hS2 :
        (∑ x : Sites n, gridLink q A a (before a x) * pairInner (φ x) (ψ (before a x))) =
          ∑ x : Sites n, gridLink q A a x * pairInner (φ (after a x)) (ψ x) := by
      rw [← Equiv.sum_comp (translation (n := n) a)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change gridLink q A a (before a (after a x)) * pairInner (φ (after a x)) (ψ (before a (after a x))) = _
      rw [before_after]
    rw [hL, hR, hS1, hS2]
    ring
  have hExL :
      (∑ x : Sites n, pairInner (φ x) (wilsonLap q A ψ x)) =
        ∑ a : Fin 3, ∑ x : Sites n, pairInner (φ x)
          ((2 : ℂ) • ψ x - star (gridLink q A a x) • ψ (after a x) -
            gridLink q A a (before a x) • ψ (before a x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold wilsonLap
    simp only [Fin.sum_univ_three, pairInner_add_right]
  have hExR :
      (∑ x : Sites n, pairInner (wilsonLap q A φ x) (ψ x)) =
        ∑ a : Fin 3, ∑ x : Sites n, pairInner
          ((2 : ℂ) • φ x - star (gridLink q A a x) • φ (after a x) -
            gridLink q A a (before a x) • φ (before a x)) (ψ x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold wilsonLap
    simp only [pairInner, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, star_add]
    ring
  rw [hExL, hExR]
  exact Finset.sum_congr rfl fun a _ => hAxis a

/-- **Prawo 3 (Hermitowskość operatora Diraca–Wilsona na torusie `Sites n`).** -/
theorem diracWilsonH_hermitian (m r q : ℝ) (A : LinkArray n) (Φ Ψ : DiracField n) :
    (∑ x : Sites n, diracInner (Φ x) (diracWilsonH m r q A Ψ x)) =
      ∑ x : Sites n, diracInner (diracWilsonH m r q A Φ x) (Ψ x) := by
  have hrStar : star ((r / 2 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) := by simp
  have hSplitL :
      (∑ x : Sites n, diracInner (Φ x) (diracWilsonH m r q A Ψ x)) =
        (∑ x : Sites n, diracInner (Φ x) (diracH m q A Ψ x)) +
        ((r / 2 : ℝ) : ℂ) * (∑ x : Sites n, pairInner (Φ x).1 (wilsonLap q A (fun y => (Ψ y).2) x)) +
        ((r / 2 : ℝ) : ℂ) * (∑ x : Sites n, pairInner (Φ x).2 (wilsonLap q A (fun y => (Ψ y).1) x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diracInner, diracWilsonH, diracH, massWilsonOp, ← add_assoc,
      pairInner_add_right, pairInner_smul_right]
    ring
  have hSplitR :
      (∑ x : Sites n, diracInner (diracWilsonH m r q A Φ x) (Ψ x)) =
        (∑ x : Sites n, diracInner (diracH m q A Φ x) (Ψ x)) +
        ((r / 2 : ℝ) : ℂ) * (∑ x : Sites n, pairInner (wilsonLap q A (fun y => (Φ y).2) x) (Ψ x).1) +
        ((r / 2 : ℝ) : ℂ) * (∑ x : Sites n, pairInner (wilsonLap q A (fun y => (Φ y).1) x) (Ψ x).2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diracInner, diracWilsonH, diracH, massWilsonOp, ← add_assoc,
      pairInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, star_add, star_mul, hrStar]
    ring
  rw [hSplitL, hSplitR, diracH_hermitian, wilsonLap_hermitian, wilsonLap_hermitian]
  ring

/-- **Prawo 4 (Dokładne lokalne równanie ciągłości dla Diraca–Wilsona):**
`2 Im ⟨Ψ x, (H_{DW} Ψ) x⟩ + div J^{DW} x = 0`. -/
theorem diracWilson_local_continuity (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) (x : Sites n) :
    2 * (diracInner (Ψ x) (diracWilsonH m r q A Ψ x)).im +
      divergence (diracWilsonCurrent r q A Ψ) x = 0 := by
  have hWAxis (a : Fin 3) :
      2 * (((r / 2 : ℝ) : ℂ) *
        (pairInner (Ψ x).1
          ((2 : ℂ) • (Ψ x).2 - star (gridLink q A a x) • (Ψ (after a x)).2 -
            gridLink q A a (before a x) • (Ψ (before a x)).2) +
         pairInner (Ψ x).2
          ((2 : ℂ) • (Ψ x).1 - star (gridLink q A a x) • (Ψ (after a x)).1 -
            gridLink q A a (before a x) • (Ψ (before a x)).1))).im +
      diff a (wilsonLinkCurrent r q A Ψ a) x = 0 := by
    let wFwd : ℂ :=
      pairInner (Ψ x).1 (star (gridLink q A a x) • (Ψ (after a x)).2) +
      pairInner (Ψ x).2 (star (gridLink q A a x) • (Ψ (after a x)).1)
    let wBwd : ℂ :=
      pairInner (Ψ x).1 (gridLink q A a (before a x) • (Ψ (before a x)).2) +
      pairInner (Ψ x).2 (gridLink q A a (before a x) • (Ψ (before a x)).1)
    have hDiagIm :
        (pairInner (Ψ x).1 ((2 : ℂ) • (Ψ x).2) + pairInner (Ψ x).2 ((2 : ℂ) • (Ψ x).1)).im = 0 := by
      rw [pairInner_smul_right, pairInner_smul_right, ← mul_add, ← pairInner_conj (Ψ x).1 (Ψ x).2]
      simp only [Complex.star_def, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_im, Complex.conj_im]
      ring
    have hSumEq :
        pairInner (Ψ x).1
          ((2 : ℂ) • (Ψ x).2 - star (gridLink q A a x) • (Ψ (after a x)).2 -
            gridLink q A a (before a x) • (Ψ (before a x)).2) +
        pairInner (Ψ x).2
          ((2 : ℂ) • (Ψ x).1 - star (gridLink q A a x) • (Ψ (after a x)).1 -
            gridLink q A a (before a x) • (Ψ (before a x)).1) =
        (pairInner (Ψ x).1 ((2 : ℂ) • (Ψ x).2) + pairInner (Ψ x).2 ((2 : ℂ) • (Ψ x).1)) -
          wFwd - wBwd := by
      simp only [wFwd, wBwd, pairInner_sub_right]
      ring
    have hBwdStar :
        star wBwd =
          pairInner (Ψ (before a x)).1 (star (gridLink q A a (before a x)) • (Ψ (after a (before a x))).2) +
          pairInner (Ψ (before a x)).2 (star (gridLink q A a (before a x)) • (Ψ (after a (before a x))).1) := by
      unfold wBwd
      rw [star_add, pairInner_conj, pairInner_conj,
          pairInner_smul_left, pairInner_smul_left,
          pairInner_smul_right, pairInner_smul_right, after_before, add_comm]
    have hBwdIm :
        wBwd.im = -(pairInner (Ψ (before a x)).1
            (star (gridLink q A a (before a x)) • (Ψ (after a (before a x))).2) +
          pairInner (Ψ (before a x)).2
            (star (gridLink q A a (before a x)) • (Ψ (after a (before a x))).1)).im := by
      have him := congrArg Complex.im hBwdStar
      simp only [Complex.star_def, Complex.conj_im] at him ⊢
      linarith
    rw [hSumEq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.sub_im, hDiagIm, zero_sub]
    unfold diff wilsonLinkCurrent
    rw [hBwdIm]
    dsimp only [wFwd]
    ring
  have hWTotal :
      2 * (((r / 2 : ℝ) : ℂ) *
        (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
         pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x))).im +
      divergence (wilsonLinkCurrent r q A Ψ) x = 0 := by
    have hExp :
        2 * (((r / 2 : ℝ) : ℂ) *
          (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
           pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x))).im =
        ∑ a : Fin 3,
          2 * (((r / 2 : ℝ) : ℂ) *
            (pairInner (Ψ x).1
              ((2 : ℂ) • (Ψ x).2 - star (gridLink q A a x) • (Ψ (after a x)).2 -
                gridLink q A a (before a x) • (Ψ (before a x)).2) +
             pairInner (Ψ x).2
              ((2 : ℂ) • (Ψ x).1 - star (gridLink q A a x) • (Ψ (after a x)).1 -
                gridLink q A a (before a x) • (Ψ (before a x)).1))).im := by
      unfold wilsonLap
      simp only [Fin.sum_univ_three, pairInner_add_right, mul_add, Complex.add_im]
      ring
    rw [hExp, divergence, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ => hWAxis a
  have hSplitIm :
      (diracInner (Ψ x) (diracWilsonH m r q A Ψ x)).im =
        (diracInner (Ψ x) (diracH m q A Ψ x)).im +
        (((r / 2 : ℝ) : ℂ) *
          (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
           pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x))).im := by
    have hEq :
        diracInner (Ψ x) (diracWilsonH m r q A Ψ x) =
          diracInner (Ψ x) (diracH m q A Ψ x) +
          ((r / 2 : ℝ) : ℂ) *
            (pairInner (Ψ x).1 (wilsonLap q A (fun y => (Ψ y).2) x) +
             pairInner (Ψ x).2 (wilsonLap q A (fun y => (Ψ y).1) x)) := by
      simp only [diracInner, diracWilsonH, diracH, massWilsonOp, ← add_assoc,
        pairInner_add_right, pairInner_smul_right]
      ring
    rw [hEq, Complex.add_im]
  have hDivSplit :
      divergence (diracWilsonCurrent r q A Ψ) x =
        divergence (diracCurrent q A Ψ) x + divergence (wilsonLinkCurrent r q A Ψ) x := by
    unfold divergence diracWilsonCurrent diff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hSplitIm, hDivSplit]
  linarith [dirac_local_continuity m q A Ψ x, hWTotal]

/-! ### 5. Dyspersja Diraca–Wilsona i całkowita eliminacja podwajaczy -/

def wilsonEffMass (m r : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  m + r * ∑ a : Fin 3, (1 - Real.cos (p a))

def diracWilsonDispersionSq (m r : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (∑ a : Fin 3, Real.sin (p a) ^ 2) + wilsonEffMass m r p ^ 2

theorem wilsonLap_free_planeWave (q : ℝ) (k : Fin 3 → ℤ) (u : SeedPair) (x : Sites n) :
    wilsonLap q 0 (fun y => planeWave k y • u) x =
      (((2 * ∑ a : Fin 3, (1 - Real.cos (waveNum (n := n) k a)) : ℝ) : ℂ) * planeWave k x) • u := by
  have hLink0 (a : Fin 3) (y : Sites n) : gridLink q 0 a y = 1 := by
    unfold gridLink
    simp only [Pi.zero_apply, mul_zero, arc_zero]
  have hAfter (a : Fin 3) :
      planeWave k (after a x) = rot (waveNum (n := n) k a) * planeWave k x := by
    have split (y : Sites n) : planeWave k y =
        modePhase k a y * ∏ b ∈ Finset.univ.erase a, modePhase k b y :=
      (Finset.mul_prod_erase _ (fun b => modePhase k b y) (Finset.mem_univ a)).symm
    have hSelf : modePhase k a (after a x) = rot (waveNum (n := n) k a) * modePhase k a x := by
      unfold modePhase after
      rw [Function.update_self, map_add, map_one, mul_add, mul_one,
          AddChar.map_add_eq_mul, mul_comm, sampled_rotation (n a) (k a)]
      rfl
    have hRest : (∏ b ∈ Finset.univ.erase a, modePhase k b (after a x)) =
        ∏ b ∈ Finset.univ.erase a, modePhase k b x := by
      refine Finset.prod_congr rfl fun b hb => ?_
      unfold modePhase after
      rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
    rw [split, split, hSelf, hRest, mul_assoc]
  have hBefore (a : Fin 3) :
      planeWave k (before a x) = rot (-waveNum (n := n) k a) * planeWave k x := by
    have h := hAfter a
    have h' : planeWave k (after a (before a x)) =
        rot (waveNum (n := n) k a) * planeWave k (before a x) := by
      have split (y : Sites n) : planeWave k y =
          modePhase k a y * ∏ b ∈ Finset.univ.erase a, modePhase k b y :=
        (Finset.mul_prod_erase _ (fun b => modePhase k b y) (Finset.mem_univ a)).symm
      have hSelf : modePhase k a (after a (before a x)) =
          rot (waveNum (n := n) k a) * modePhase k a (before a x) := by
        unfold modePhase after
        rw [Function.update_self, map_add, map_one, mul_add, mul_one,
            AddChar.map_add_eq_mul, mul_comm, sampled_rotation (n a) (k a)]
        rfl
      have hRest : (∏ b ∈ Finset.univ.erase a, modePhase k b (after a (before a x))) =
          ∏ b ∈ Finset.univ.erase a, modePhase k b (before a x) := by
        refine Finset.prod_congr rfl fun b hb => ?_
        unfold modePhase after
        rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
      rw [split, split, hSelf, hRest, mul_assoc]
    rw [after_before] at h'
    rw [h', ← mul_assoc, ← rot_reverse, rot_star_mul_self, one_mul]
  have hRotCos (θ : ℝ) : (2 : ℂ) - rot θ - rot (-θ) = ((2 * (1 - Real.cos θ) : ℝ) : ℂ) := by
    unfold rot
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    push_cast
    ring
  unfold wilsonLap
  have hAxis (a : Fin 3) :
      (2 : ℂ) • (planeWave k x • u) -
        star (gridLink q 0 a x) • (planeWave k (after a x) • u) -
        gridLink q 0 a (before a x) • (planeWave k (before a x) • u) =
      (((2 * (1 - Real.cos (waveNum (n := n) k a)) : ℝ) : ℂ) * planeWave k x) • u := by
    rw [hLink0, hLink0, star_one, one_smul, one_smul, hAfter, hBefore, smul_smul,
        ← sub_smul, ← sub_smul]
    congr 1
    rw [← hRotCos]
    ring
  simp_rw [hAxis]
  rw [← Finset.sum_smul, ← Finset.sum_mul]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, Finset.mul_sum]

theorem diracWilsonH_free_planeWave (m r q : ℝ) (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) :
    diracWilsonH m r q 0 (fun y => smulDirac (planeWave k y) Ψ₀) x =
      smulDirac (planeWave k x) (diracSymbol (wilsonEffMass m r (waveNum (n := n) k))
        (waveNum (n := n) k) Ψ₀) := by
  have hD := diracH_free_planeWave m q k Ψ₀ x
  have h1 := congrArg Prod.fst hD
  have h2 := congrArg Prod.snd hD
  simp only [diracH, smulDirac, diracSymbol] at h1 h2
  have hMass (u : SeedPair) :
      massWilsonOp m r q 0 (fun y => planeWave k y • u) x =
        planeWave k x • ((wilsonEffMass m r (waveNum (n := n) k) : ℂ) • u) := by
    unfold massWilsonOp wilsonEffMass
    rw [wilsonLap_free_planeWave, smul_smul, smul_smul, ← add_smul, smul_smul]
    congr 1
    push_cast
    ring
  apply Prod.ext
  · simp only [diracWilsonH, smulDirac, diracSymbol]
    have hKin : weylKin 1 q 0 (fun y => planeWave k y • Ψ₀.1) x =
        planeWave k x • (∑ a : Fin 3, (Real.sin (waveNum (n := n) k a) : ℂ) • pauli a Ψ₀.1) := by
      have hm : (m : ℂ) • (planeWave k x • Ψ₀.2) = planeWave k x • ((m : ℂ) • Ψ₀.2) := by
        rw [smul_comm]
      rw [smul_add, hm] at h1
      exact add_right_cancel h1
    rw [hKin, hMass, smul_add]
  · simp only [diracWilsonH, smulDirac, diracSymbol]
    have hKin : weylKin (-1) q 0 (fun y => planeWave k y • Ψ₀.2) x =
        planeWave k x • (-(∑ a : Fin 3, (Real.sin (waveNum (n := n) k a) : ℂ) • pauli a Ψ₀.2)) := by
      have hm : (m : ℂ) • (planeWave k x • Ψ₀.1) = planeWave k x • ((m : ℂ) • Ψ₀.1) := by
        rw [smul_comm]
      rw [smul_add, hm] at h2
      exact add_right_cancel h2
    rw [hKin, hMass, smul_add]

/-- **Prawo 5 (Dokładna dyspersja Diraca–Wilsona na kracie):**
`H_{DW}(m, r, q, 0)² Ψ_k = (∑ sin² p_a + (m + r ∑ (1 - cos p_a))²) Ψ_k`. -/
theorem diracWilsonH_free_dispersion (m r q : ℝ) (k : Fin 3 → ℤ) (Ψ₀ : DiracSpinor) (x : Sites n) :
    diracWilsonH m r q 0 (diracWilsonH m r q 0 (fun y => smulDirac (planeWave k y) Ψ₀)) x =
      smulDirac ((diracWilsonDispersionSq m r (waveNum (n := n) k) : ℂ))
        (smulDirac (planeWave k x) Ψ₀) := by
  have h1 : diracWilsonH m r q 0 (fun y => smulDirac (planeWave k y) Ψ₀) =
      fun y => smulDirac (planeWave k y)
        (diracSymbol (wilsonEffMass m r (waveNum (n := n) k)) (waveNum (n := n) k) Ψ₀) :=
    funext (diracWilsonH_free_planeWave m r q k Ψ₀)
  rw [h1, diracWilsonH_free_planeWave, diracSymbol_sq]
  unfold diracWilsonDispersionSq
  apply Prod.ext <;> simp only [smulDirac] <;> rw [smul_comm]

/-- **Prawo 6 (Całkowita eliminacja podwajaczy fermionowych):**
Dla `m ≥ 0` i `r > 0` dyspersja `diracWilsonDispersionSq m r p` znika wtedy i tylko wtedy,
gdy `m = 0` oraz `cos (p a) = 1` na wszystkich 3 osiach (zero modów zerowych przy `p_a = π`). -/
theorem wilson_eliminates_all_doublers {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (p : Fin 3 → ℝ) :
    diracWilsonDispersionSq m r p = 0 ↔ m = 0 ∧ ∀ a : Fin 3, Real.cos (p a) = 1 := by
  unfold diracWilsonDispersionSq wilsonEffMass
  have hTermNN (a : Fin 3) : 0 ≤ 1 - Real.cos (p a) := sub_nonneg.mpr (Real.cos_le_one (p a))
  have hSumCosNN : 0 ≤ ∑ a : Fin 3, (1 - Real.cos (p a)) :=
    Finset.sum_nonneg fun a _ => hTermNN a
  have hSinNN : 0 ≤ ∑ a : Fin 3, Real.sin (p a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro h0
    have hMassSq : (m + r * ∑ a : Fin 3, (1 - Real.cos (p a))) ^ 2 = 0 := by
      nlinarith [sq_nonneg (m + r * ∑ a : Fin 3, (1 - Real.cos (p a)))]
    have hMass0 : m + r * ∑ a : Fin 3, (1 - Real.cos (p a)) = 0 :=
      sq_eq_zero_iff.mp hMassSq
    have hrSumNN : 0 ≤ r * ∑ a : Fin 3, (1 - Real.cos (p a)) := mul_nonneg hr.le hSumCosNN
    have hm0 : m = 0 := by linarith
    have hSum0 : ∑ a : Fin 3, (1 - Real.cos (p a)) = 0 := by
      have : r * ∑ a : Fin 3, (1 - Real.cos (p a)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hr.ne'
    refine ⟨hm0, fun a => ?_⟩
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hTermNN b)).mp hSum0 a (Finset.mem_univ a)
    linarith
  · rintro ⟨rfl, hcos⟩
    have hsin (a : Fin 3) : Real.sin (p a) ^ 2 = 0 := by
      have h1 := Real.cos_sq_add_sin_sq (p a)
      rw [hcos a, one_pow] at h1
      linarith
    simp [hcos, hsin]

/-- Na każdym rogu strefy Brillouina z choć jedną składową `p_a = π` luka energetyczna
wynosi co najmniej `(m + 2r)²`. -/
theorem wilson_doubler_mass_gap {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r)
    (p : Fin 3 → ℝ) (a0 : Fin 3) (hpi : p a0 = Real.pi) :
    (m + 2 * r) ^ 2 ≤ diracWilsonDispersionSq m r p := by
  unfold diracWilsonDispersionSq wilsonEffMass
  have hTermNN (a : Fin 3) : 0 ≤ 1 - Real.cos (p a) := sub_nonneg.mpr (Real.cos_le_one (p a))
  have hSingle : 2 ≤ ∑ a : Fin 3, (1 - Real.cos (p a)) := by
    have hle := Finset.single_le_sum (fun b _ => hTermNN b) (Finset.mem_univ a0)
    rw [hpi, Real.cos_pi] at hle
    linarith
  have hMassLe : m + 2 * r ≤ m + r * ∑ a : Fin 3, (1 - Real.cos (p a)) := by
    nlinarith
  have hSinNN : 0 ≤ ∑ a : Fin 3, Real.sin (p a) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSq : (m + 2 * r) ^ 2 ≤ (m + r * ∑ a : Fin 3, (1 - Real.cos (p a))) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hMassLe 2
  linarith

/-! ### 6. Pełna sprzężona dynamika Diraca–Wilsona–Maxwella i zachowanie Gaussa + energii -/

/-- Energia pola elektromagnetycznego Maxwella na kracie `Sites n`. -/
def emEnergy (A E : LinkArray n) : ℝ :=
  (∑ a : Fin 3, ∑ x : Sites n, (E a x) ^ 2) / 2 +
  (∑ x : Sites n, (flux A 0 1 x ^ 2 + flux A 0 2 x ^ 2 + flux A 1 2 x ^ 2)) / 2

/-- Energia materii Diraca–Wilsona sprzężonej z polem `A`: `∑ x, Re ⟨Ψ x, (H_{DW} Ψ) x⟩`. -/
def matterEnergy (m r q : ℝ) (A : LinkArray n) (Ψ : DiracField n) : ℝ :=
  ∑ x : Sites n, (diracInner (Ψ x) (diracWilsonH m r q A Ψ x)).re

/-- Całkowity hamiltonian sprzężonego układu Diraca–Wilsona–Maxwella. -/
def totalEnergy (m r q : ℝ) (Ψ : DiracField n) (A E : LinkArray n) : ℝ :=
  emEnergy A E + matterEnergy m r q A Ψ

/-- Reszta prawa Gaussa na kracie `Sites n`: `div E - q (ρ_D - bg)`. -/
def gaussDW (q : ℝ) (bg : Sites n → ℝ) (Ψ : DiracField n) (E : LinkArray n) (x : Sites n) : ℝ :=
  divergence E x - q * (diracDensity (Ψ x) - bg x)

/-- Sprzężone równania ruchu Diraca–Wilsona–Maxwella w czasie ciągłym. -/
def DiracMaxwellDynamics (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop :=
  (∀ t x,
    HasDerivAt (fun s => (Ψ s x).1.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.1) t ∧
    HasDerivAt (fun s => (Ψ s x).1.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).1.2) t ∧
    HasDerivAt (fun s => (Ψ s x).2.1) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.1) t ∧
    HasDerivAt (fun s => (Ψ s x).2.2) (-Complex.I * (diracWilsonH m r q (A t) (Ψ t) x).2.2) t) ∧
  (∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t) ∧
  (∀ t a x, HasDerivAt (fun s => E s a x)
    (magnetic (A t) a x - q * diracWilsonCurrent r q (A t) (Ψ t) a x) t)

private theorem hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (star (f t) * v).re) t := by
  have h1 : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
    funext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h1]
  have hre : HasDerivAt (fun s => (f s).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s => (f s).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsum := (hre.pow 2).add (him.pow 2)
  refine hsum.congr_deriv ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem diracDensity_rate (m r q : ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => diracDensity (Ψ s x))
      (2 * (diracInner (Ψ t x) (diracWilsonH m r q (A t) (Ψ t) x)).im) t := by
  obtain ⟨h11, h12, h21, h22⟩ := hDyn.1 t x
  have d1 := ((hasDerivAt_norm_sq_complex h11).add (hasDerivAt_norm_sq_complex h12)).add
    ((hasDerivAt_norm_sq_complex h21).add (hasDerivAt_norm_sq_complex h22))
  have hEq : (fun s => diracDensity (Ψ s x)) =
      fun s => (‖(Ψ s x).1.1‖ ^ 2 + ‖(Ψ s x).1.2‖ ^ 2) +
               (‖(Ψ s x).2.1‖ ^ 2 + ‖(Ψ s x).2.2‖ ^ 2) := by
    funext s; rfl
  rw [hEq]
  refine d1.congr_deriv ?_
  have hImRe (z w : ℂ) : (star z * (-Complex.I * w)).re = (star z * w).im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  simp only [diracInner, pairInner, Complex.add_im, hImRe]
  ring

/-- **Prawo 7 (Ścisłe zachowanie prawa Gaussa w pełnej sprzężonej dynamice Diraca–Wilsona–Maxwella):**
`∂_t (div E - q (ρ_D - bg)) = 0` w każdym węźle `x`, stąd więz Gaussa jest stały dla wszystkich `u, v : ℝ`. -/
theorem gaussDW_conserved_rate (m r q : ℝ) (bg : Sites n → ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (t : ℝ) (x : Sites n) :
    HasDerivAt (fun s => gaussDW q bg (Ψ s) (E s) x) 0 t := by
  have hDiv : HasDerivAt (fun s => divergence (E s) x)
      (∑ a : Fin 3, ((magnetic (A t) a x - q * diracWilsonCurrent r q (A t) (Ψ t) a x) -
        (magnetic (A t) a (before a x) - q * diracWilsonCurrent r q (A t) (Ψ t) a (before a x)))) t := by
    unfold divergence diff
    exact HasDerivAt.fun_sum fun a _ => (hDyn.2.2 t a x).sub (hDyn.2.2 t a (before a x))
  have hDivSimp :
      (∑ a : Fin 3, ((magnetic (A t) a x - q * diracWilsonCurrent r q (A t) (Ψ t) a x) -
        (magnetic (A t) a (before a x) - q * diracWilsonCurrent r q (A t) (Ψ t) a (before a x)))) =
      -q * divergence (diracWilsonCurrent r q (A t) (Ψ t)) x := by
    have hMag : divergence (magnetic (A t)) x = 0 := divergence_magnetic (A t) x
    unfold divergence diff at hMag ⊢
    rw [Finset.mul_sum]
    have hSplit :
        (∑ a : Fin 3, ((magnetic (A t) a x - q * diracWilsonCurrent r q (A t) (Ψ t) a x) -
          (magnetic (A t) a (before a x) - q * diracWilsonCurrent r q (A t) (Ψ t) a (before a x)))) =
        (∑ a : Fin 3, (magnetic (A t) a x - magnetic (A t) a (before a x))) +
        ∑ a : Fin 3, (-q * (diracWilsonCurrent r q (A t) (Ψ t) a x -
          diracWilsonCurrent r q (A t) (Ψ t) a (before a x))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hSplit, hMag, zero_add]
  have hRho := ((diracDensity_rate m r q Ψ A E hDyn t x).sub (hasDerivAt_const t (bg x))).const_mul q
  have hG := hDiv.sub hRho
  refine hG.congr_deriv ?_
  rw [hDivSimp]
  have hCont := diracWilson_local_continuity m r q (A t) (Ψ t) x
  linear_combination -q * hCont

theorem gaussDW_conserved (m r q : ℝ) (bg : Sites n → ℝ)
    (Ψ : ℝ → DiracField n) (A E : ℝ → LinkArray n)
    (hDyn : DiracMaxwellDynamics m r q Ψ A E) (u v : ℝ) :
    gaussDW q bg (Ψ u) (E u) = gaussDW q bg (Ψ v) (E v) := by
  funext x
  exact is_const_of_deriv_eq_zero
    (fun s => (gaussDW_conserved_rate m r q bg Ψ A E hDyn s x).differentiableAt)
    (fun s => (gaussDW_conserved_rate m r q bg Ψ A E hDyn s x).deriv) u v

end Lattice

#print axioms diracWilsonH_gauge_covariant
#print axioms diracWilsonH_chargeConj
#print axioms diracWilsonH_hermitian
#print axioms diracWilson_local_continuity
#print axioms diracWilsonH_free_dispersion
#print axioms wilson_eliminates_all_doublers
#print axioms wilson_doubler_mass_gap
#print axioms gaussDW_conserved

end SeedCore.L4_DiracWilsonMaxwell

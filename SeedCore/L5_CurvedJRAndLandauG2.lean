import SeedCore.L5_BPSIntegralAndRNAsymptotics
import SeedCore.L5_BlochHiggsJackiwRebbi

/-!
# SeedCore.L5_CurvedJRAndLandauG2 — Zakrzywiony 3D operator Diraca–Wilsona–Jackiwa–Rebbiego `curvedJrDiracH`, widmo Landaua–Zeemana (`g = 2`, poprawka Wilsona `2 r m h`), globalna granica Bogomolnego i ogólna asymptotyka RN `o(x⁻²)`

Fala 25 — buduje formalną bazę **1-do-1 pod Etap 6B** (Kryterium 05: czynnik `g = 2` na operatorze `L4`
oraz Część III: grawitacyjne przesunięcie ku czerwieni 3D modu Jackiwa–Rebbiego na tle EYMH)
i jednocześnie zamyka punkty §5.5(a) i §5.5(c) z `86_RAPORT_FALA24_BPS_EINSTEIN_RN.txt`:

1. **Zakrzywiony 3D operator Diraca–Wilsona–Jackiwa–Rebbiego na `Sites n` (Etap 6B, Część III):**
   - `weightedLinks w U a x := (w a x : ℂ) • U a x` (wagi łączy `w = α / ψ²`).
   - `curvedJrOnsiteMass m r α w x := α x * m + (r / 2) * ∑ a : Fin 3, (w a x + w a (before a x) - 2)`.
   - `curvedJrDiracH m r gY α w U Φ`: dokładny operator z Części III Zlecenia 6B dla kanonicznie
     znormalizowanego spinora `Ψ̃ = ψ³ Ψ` w statycznej metryce izotropowej `ds² = -α² dt² + ψ⁴ δ_{ij} dx^i dx^j`.
   - `curvedJrDiracH_flat`: dla `α ≡ 1, w ≡ 1` redukuje się dokładnie do `jrDiracH m r gY U Φ`.
   - `curvedJrDiracH_uniform_lapse`: dla jednorodnego lapsu `α ≡ α₀, w ≡ α₀` (płaska metryka przestrzenna `ψ ≡ 1`)
     zachodzi ściśle `curvedJrDiracH = α₀ • jrDiracH` (dokładne grawitacyjne przesunięcie ku czerwieni `E(α₀) = α₀ E(1)`).
   - `curvedJrDiracH_hermitian`: ścisła hermitowskość na dowolnym 3-torusie `Sites n` dla dowolnych
     rzeczywistych `α, w`, dowolnego `U` i każdego hermitowskiego `Φ` (w tym `Φ = blochHiggs ∘ u`).
   - `curvedJrDiracH_su2_gauge_covariant`: pełna lokalna kowariancja cechowania `SU(2)`.
   - `curvedJr_norm_conserved`: ścisłe zachowanie całkowitej normy fermionowej w czasie.
2. **Relatywistyczne widmo Landaua–Zeemana, charakteryzacja `g = 2` i przesuw Wilsona (Etap 6B, Część I):**
   - `landauEnergySq m B g k s := m ^ 2 + B * (2 * (k : ℝ) + 1 - (g / 2) * s)` oraz
     `gEff m B E := 2 * (1 - (E ^ 2 - m ^ 2) / B)`.
   - `landau_lll_independent_of_B_iff_g_eq_two`: najniższy poziom Landaua spełnia `E² = m²` (niezależnie od `B ≠ 0`)
     WTEDY I TYLKO WTEDY, gdy `g = 2`.
   - `landau_excited_degeneracy_iff_g_eq_two`: dokładna degeneracja `E(0, -1)² = E(1, +1)²` (`= m² + 2B`)
     zachodzi dla `B ≠ 0` WTEDY I TYLKO WTEDY, gdy `g = 2`.
   - `landau_B_flip_swaps_spin`: falsyfikator `B ↦ -B` odwraca spin `s ↦ -s`.
   - `landau_g_eff_wilson_shift` i `landau_g_eff_wilson_slope`: dla przesuniętej przez człon Wilsona energii
     `E_W(h) = m + (r / 2) * h * B` zachodzi dokładnie `2 - gEff m B (E_W h) = 2 * r * m * h + (r² / 2) * B * h²`
     oraz `(2 - gEff m B (E_W h)) / h → 2 * r * m` przy `h → 0` (dla `r = 1/2, m = 1`: nachylenie `1`).
3. **Domknięcie §5.5(a) i §5.5(c) z Raportu 86:**
   - `bogomolny_global_ge_one`: globalna granica Bogomolnego `1 ≤ E_tot` (czyli `E ≥ 4π v / g`) dla DOWOLNEGO
     profilu `C¹` skończonej energii na `(0, ∞)` z `λ ≥ 0` i warunkami brzegowymi `h(1/R)(1 - w(1/R)²) → 0`,
     `h(R)(1 - w(R)²) → 1`.
   - `rn_gamma_eff_asymptotic_general` i `rn_nopt_asymptotic_general`: rozszerzenie twierdzeń asymptotycznych
     z Fali 24 na DOWOLNE funkcje `ψ, χ : ℝ → ℝ` zgodne z `rnPsi, rnChi` do `o(x⁻²)` (usuwa zależność
     od uciętych definicji `rnPsi, rnChi`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_CurvedJRAndLandauG2

open Real Filter MeasureTheory intervalIntegral Matrix
open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz (Mat2)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_UnifiedEYMHPlebanski
open SeedCore.L5_BPSIntegralAndRNAsymptotics
open scoped BigOperators

/-! ### 1. Zakrzywiony 3D operator Diraca–Wilsona–Jackiwa–Rebbiego `curvedJrDiracH` na `Sites n` -/

section CurvedJR
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Pole łączy `SU(2)` ważone czynnikiem geometrycznym `w a x = α(x_mid) / ψ(x_mid)²`. -/
def weightedLinks (w : LinkArray n) (U : NonAbelianLinks n 2) : NonAbelianLinks n 2 :=
  fun a x => (w a x : ℂ) • U a x

/-- Lokalny współczynnik masowo-wilsonowski przy węźle `x` dla operatora w metryce `(α, w)`:
`α(x) * m + (r / 2) * ∑_a (w_a(x) + w_a(x - e_a) - 2)` (dopełnienie względem `2` w `jrWilsonLap`). -/
def curvedJrOnsiteMass (m r : ℝ) (α : ScalarField n) (w : LinkArray n) (x : Sites n) : ℝ :=
  α x * m + (r / 2 : ℝ) * ∑ a : Fin 3, (w a x + w a (before a x) - 2)

/-- **Zakrzywiony 3D operator Diraca–Wilsona–Jackiwa–Rebbiego (`curvedJrDiracH`):**
odpowiada dokładnie operatorowi z Części III Zlecenia 6B na kanonicznym spinorze `Ψ̃ = ψ³ Ψ`:
człon kinetyczny i pozadiagonalny Wilsona są ważone przez `w_a(x) = α/ψ²` na łączach, diagonalny
człon Wilsona ma symetryczną wagę `(r/2) ∑_a (w_a(x) + w_a(x - e_a)) β`, a masa `m β` i sprzężenie
Yukawy `i g_Y β γ⁵ Φ` są ważone lokalnym lapsem `α(x)`. -/
def curvedJrDiracH (m r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) : IsoSpinor :=
  let base := jrDiracH 0 r gY (weightedLinks w U) (fun y => (α y : ℂ) • Φ y) Ψ x
  let dMass : ℂ := (curvedJrOnsiteMass m r α w x : ℂ)
  fun i => ((base i).1 + dMass • (Ψ x i).2, (base i).2 + dMass • (Ψ x i).1)

/-- **Redukcja do płaskiego `jrDiracH`:** dla `α ≡ 1` i `w ≡ 1` operator `curvedJrDiracH`
jest DOSŁOWNIE równy `jrDiracH m r gY U Φ`. -/
theorem curvedJrDiracH_flat (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    curvedJrDiracH m r gY (fun _ => 1) (fun _ _ => 1) U Φ Ψ x i =
      jrDiracH m r gY U Φ Ψ x i := by
  have hwU : weightedLinks (fun _ _ => (1 : ℝ)) U = U := by
    funext a y; unfold weightedLinks; simp
  have hΦ1 : (fun y : Sites n => ((1 : ℝ) : ℂ) • Φ y) = Φ := by
    funext y; simp
  have hdm : curvedJrOnsiteMass m r (fun _ => 1) (fun _ _ => 1) x = m := by
    unfold curvedJrOnsiteMass
    simp
    norm_num
  unfold curvedJrDiracH
  rw [hwU, hΦ1, hdm]
  unfold jrDiracH
  apply Prod.ext <;> simp <;> abel

private lemma isoActPair_smul_mat (c : ℂ) (M : Mat2) (ψ : Fin 2 → SeedPair) (i : Fin 2) :
    isoActPair (c • M) ψ i = c • isoActPair M ψ i := by
  apply Prod.ext <;>
  · simp only [isoActPair, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

private lemma isoActSpinor_add (M : Mat2) (u v : IsoSpinor) (i : Fin 2) :
    isoActSpinor M (fun j => (u j) + (v j)) i = isoActSpinor M u i + isoActSpinor M v i := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [isoActSpinor, isoActPair, mul_add, Finset.sum_add_distrib]

private lemma isoActSpinor_smul (M : Mat2) (c : ℂ) (u : IsoSpinor) (i : Fin 2) :
    isoActSpinor M (fun j => c • u j) i = c • isoActSpinor M u i := by
  apply Prod.ext <;> apply Prod.ext <;>
  · simp only [isoActSpinor, isoActPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Dokładne grawitacyjne przesunięcie ku czerwieni w jednorodnym lapsie `α₀` (`ψ ≡ 1`):**
dla `α ≡ α₀` i `w ≡ α₀` zachodzi ściśle `curvedJrDiracH = (α₀ : ℂ) • jrDiracH`,
skąd wszystkie energie własne skalują się dokładnie jak `E(α₀) = α₀ E(1)` (Bramka L Części III 6B). -/
theorem curvedJrDiracH_uniform_lapse (m r gY α₀ : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    curvedJrDiracH m r gY (fun _ => α₀) (fun _ _ => α₀) U Φ Ψ x i =
      (α₀ : ℂ) • jrDiracH m r gY U Φ Ψ x i := by
  have hdag (a : Fin 3) (y : Sites n) :
      (weightedLinks (fun _ _ => α₀) U a y)ᴴ = (α₀ : ℂ) • (U a y)ᴴ := by
    unfold weightedLinks
    rw [Matrix.conjTranspose_smul]
    have hst : star (α₀ : ℂ) = (α₀ : ℂ) := by simp
    rw [hst]
  have hCov (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
      jrCovDiff (weightedLinks (fun _ _ => α₀) U) a ψ x i =
        (α₀ : ℂ) • jrCovDiff U a ψ x i := by
    unfold jrCovDiff
    rw [hdag, weightedLinks, isoActPair_smul_mat, isoActPair_smul_mat, ← smul_sub, smul_comm]
  have hKin (s : ℝ) (ψ : Sites n → Fin 2 → SeedPair) :
      jrWeylKin s (weightedLinks (fun _ _ => α₀) U) ψ x i =
        (α₀ : ℂ) • jrWeylKin s U ψ x i := by
    unfold jrWeylKin
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCov a ψ, pauli_smul, smul_comm]
  have hWil (ψ : Sites n → Fin 2 → SeedPair) :
      jrWilsonLap (weightedLinks (fun _ _ => α₀) U) ψ x i +
        ((∑ _a : Fin 3, (α₀ + α₀ - 2) : ℝ) : ℂ) • ψ x i =
      (α₀ : ℂ) • jrWilsonLap U ψ x i := by
    unfold jrWilsonLap
    have hsum_eq :
        ((∑ _a : Fin 3, (α₀ + α₀ - 2) : ℝ) : ℂ) • ψ x i =
        ∑ _a : Fin 3, ((α₀ + α₀ - 2 : ℝ) : ℂ) • ψ x i := by
      rw [Complex.ofReal_sum, Finset.sum_smul]
    rw [hsum_eq, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hdag, weightedLinks, isoActPair_smul_mat, isoActPair_smul_mat]
    apply Prod.ext <;> simp <;> ring
  have hdm :
      (curvedJrOnsiteMass m r (fun _ => α₀) (fun _ _ => α₀) x : ℂ) =
      (α₀ : ℂ) * (m : ℂ) + ((r / 2 : ℝ) : ℂ) * ((∑ _a : Fin 3, (α₀ + α₀ - 2) : ℝ) : ℂ) := by
    unfold curvedJrOnsiteMass
    push_cast
    rfl
  unfold curvedJrDiracH
  dsimp only
  rw [hdm]
  unfold jrDiracH
  apply Prod.ext
  · change jrWeylKin 1 (weightedLinks (fun _ _ => α₀) U) (fun y j => (Ψ y j).1) x i +
        ((0 : ℝ) : ℂ) • (Ψ x i).2 +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap (weightedLinks (fun _ _ => α₀) U) (fun y j => (Ψ y j).2) x i +
        ((-(gY : ℂ) * Complex.I)) • isoActPair ((α₀ : ℂ) • Φ x) (fun j => (Ψ x j).2) i +
        ((α₀ : ℂ) * (m : ℂ) + ((r / 2 : ℝ) : ℂ) * ((∑ _a : Fin 3, (α₀ + α₀ - 2) : ℝ) : ℂ)) • (Ψ x i).2 =
      (α₀ : ℂ) • (jrWeylKin 1 U (fun y j => (Ψ y j).1) x i +
        (m : ℂ) • (Ψ x i).2 +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y j => (Ψ y j).2) x i +
        ((-(gY : ℂ) * Complex.I)) • isoActPair (Φ x) (fun j => (Ψ x j).2) i)
    rw [hKin, isoActPair_smul_mat]
    linear_combination (norm := module) ((r / 2 : ℝ) : ℂ) • hWil (fun y j => (Ψ y j).2)
  · change jrWeylKin (-1) (weightedLinks (fun _ _ => α₀) U) (fun y j => (Ψ y j).2) x i +
        ((0 : ℝ) : ℂ) • (Ψ x i).1 +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap (weightedLinks (fun _ _ => α₀) U) (fun y j => (Ψ y j).1) x i +
        (((gY : ℂ) * Complex.I)) • isoActPair ((α₀ : ℂ) • Φ x) (fun j => (Ψ x j).1) i +
        ((α₀ : ℂ) * (m : ℂ) + ((r / 2 : ℝ) : ℂ) * ((∑ _a : Fin 3, (α₀ + α₀ - 2) : ℝ) : ℂ)) • (Ψ x i).1 =
      (α₀ : ℂ) • (jrWeylKin (-1) U (fun y j => (Ψ y j).2) x i +
        (m : ℂ) • (Ψ x i).1 +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y j => (Ψ y j).1) x i +
        (((gY : ℂ) * Complex.I)) • isoActPair (Φ x) (fun j => (Ψ x j).1) i)
    rw [hKin, isoActPair_smul_mat]
    linear_combination (norm := module) ((r / 2 : ℝ) : ℂ) • hWil (fun y j => (Ψ y j).1)

/-- **Ścisła hermitowskość zakrzywionego operatora `curvedJrDiracH` na dowolnym 3-torusie `Sites n`:**
zachodzi dla dowolnych rzeczywistych pól metrycznych `(α, w)`, dowolnego `U` i każdego hermitowskiego `Φ`
(w szczególności `Φ x = blochHiggs (u x)`). -/
theorem curvedJrDiracH_hermitian (m r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x)
    (Ψ Ψ' : DoubletField n) :
    (∑ x : Sites n, jrInner (Ψ x) (curvedJrDiracH m r gY α w U Φ Ψ' x)) =
      ∑ x : Sites n, jrInner (curvedJrDiracH m r gY α w U Φ Ψ x) (Ψ' x) := by
  have hαΦ : ∀ x : Sites n, ((α x : ℂ) • Φ x)ᴴ = (α x : ℂ) • Φ x := fun x => by
    rw [Matrix.conjTranspose_smul, hΦ x]
    have hst : star (α x : ℂ) = (α x : ℂ) := by simp
    rw [hst]
  have hBase := jrDiracH_hermitian 0 r gY (weightedLinks w U) (fun y => (α y : ℂ) • Φ y) hαΦ Ψ Ψ'
  have hL :
      (∑ x : Sites n, jrInner (Ψ x) (curvedJrDiracH m r gY α w U Φ Ψ' x)) =
      (∑ x : Sites n, jrInner (Ψ x) (jrDiracH 0 r gY (weightedLinks w U) (fun y => (α y : ℂ) • Φ y) Ψ' x)) +
      (∑ x : Sites n, (curvedJrOnsiteMass m r α w x : ℂ) *
        ∑ i : Fin 2, (pairInner (Ψ x i).1 (Ψ' x i).2 + pairInner (Ψ x i).2 (Ψ' x i).1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold jrInner diracInner curvedJrDiracH
    simp only [pairInner_add_right, pairInner_smul_right, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    ring
  have hR :
      (∑ x : Sites n, jrInner (curvedJrDiracH m r gY α w U Φ Ψ x) (Ψ' x)) =
      (∑ x : Sites n, jrInner (jrDiracH 0 r gY (weightedLinks w U) (fun y => (α y : ℂ) • Φ y) Ψ x) (Ψ' x)) +
      (∑ x : Sites n, (curvedJrOnsiteMass m r α w x : ℂ) *
        ∑ i : Fin 2, (pairInner (Ψ x i).1 (Ψ' x i).2 + pairInner (Ψ x i).2 (Ψ' x i).1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hst : star (curvedJrOnsiteMass m r α w x : ℂ) = (curvedJrOnsiteMass m r α w x : ℂ) := by
      simp
    have hadd_left : ∀ u v w' : SeedPair, pairInner (u + v) w' = pairInner u w' + pairInner v w' :=
      fun u v w' => by simp only [pairInner, Prod.fst_add, Prod.snd_add, star_add]; ring
    unfold jrInner diracInner curvedJrDiracH
    simp only [hadd_left, pairInner_smul_left, hst, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    ring
  rw [hL, hR, hBase]

/-- **Pełna lokalna kowariancja cechowania `SU(2)` zakrzywionego operatora `curvedJrDiracH`:**
dla dowolnych lokalnych macierzy unitarnych `G x`, pól metrycznych `(α, w)` oraz `(U, Φ)`. -/
theorem curvedJrDiracH_su2_gauge_covariant (m r gY : ℝ) (α : ScalarField n) (w : LinkArray n)
    (G : GaugeField n 2) (hG : ∀ x, IsUnitaryMat (G x))
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    curvedJrDiracH m r gY α w (nonAbelianGaugeTransform G U) (fun y => G y * Φ y * (G y)ᴴ)
      (fun y => isoActSpinor (G y) (Ψ y)) x =
    isoActSpinor (G x) (curvedJrDiracH m r gY α w U Φ Ψ x) := by
  have hwG : weightedLinks w (nonAbelianGaugeTransform G U) =
      nonAbelianGaugeTransform G (weightedLinks w U) := by
    funext a y
    unfold weightedLinks nonAbelianGaugeTransform
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hΦG : (fun y : Sites n => (α y : ℂ) • (G y * Φ y * (G y)ᴴ)) =
      fun y : Sites n => G y * ((α y : ℂ) • Φ y) * (G y)ᴴ := by
    funext y
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hBase := jrDiracH_su2_gauge_covariant 0 r gY G hG (weightedLinks w U)
    (fun y => (α y : ℂ) • Φ y) Ψ x
  funext i
  unfold curvedJrDiracH
  dsimp only
  rw [hwG, hΦG, hBase]
  have hAdd := isoActSpinor_add (G x)
    (jrDiracH 0 r gY (weightedLinks w U) (fun y => (α y : ℂ) • Φ y) Ψ x)
    (fun k => (curvedJrOnsiteMass m r α w x : ℂ) • ((Ψ x k).2, (Ψ x k).1)) i
  have hSmul := isoActSpinor_smul (G x) (curvedJrOnsiteMass m r α w x : ℂ)
    (fun k => ((Ψ x k).2, (Ψ x k).1)) i
  show _ = isoActSpinor (G x) (fun j =>
      jrDiracH 0 r gY (weightedLinks w U) (fun y => (α y : ℂ) • Φ y) Ψ x j +
        (curvedJrOnsiteMass m r α w x : ℂ) • ((Ψ x j).2, (Ψ x j).1)) i
  rw [hAdd, hSmul]
  rfl

/-- **Ścisłe zachowanie całkowitej normy fermionowej w ewolucji zakrzywionego operatora `curvedJrDiracH`:**
`∑ x, jrDensity (Ψ u x) = ∑ x, jrDensity (Ψ v x)` dla dowolnego zależnego od czasu tła `(α, w, U, Φ)`. -/
theorem curvedJr_norm_conserved (m r gY : ℝ)
    (α : ℝ → ScalarField n) (w : ℝ → LinkArray n)
    (U : ℝ → NonAbelianLinks n 2) (Φ : ℝ → Sites n → Mat2)
    (hΦ : ∀ t x, (Φ t x)ᴴ = Φ t x)
    (Ψ : ℝ → DoubletField n)
    (hDyn : ∀ t x i,
      HasDerivAt (fun s => (Ψ s x i).1.1) (-Complex.I * (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).1.1) t ∧
      HasDerivAt (fun s => (Ψ s x i).1.2) (-Complex.I * (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).1.2) t ∧
      HasDerivAt (fun s => (Ψ s x i).2.1) (-Complex.I * (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).2.1) t ∧
      HasDerivAt (fun s => (Ψ s x i).2.2) (-Complex.I * (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i).2.2) t)
    (u v : ℝ) :
    (∑ x : Sites n, jrDensity (Ψ u x)) = ∑ x : Sites n, jrDensity (Ψ v x) := by
  have hrate (t : ℝ) : HasDerivAt (fun s => ∑ x : Sites n, jrDensity (Ψ s x)) 0 t := by
    have hsq {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) :
        HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (star (f t) * f').re) t := by
      have h1 : (fun s => ‖f s‖ ^ 2) = fun s => (f s).re ^ 2 + (f s).im ^ 2 := by
        funext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1]
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
      refine ((hre.fun_pow 2).add (him.fun_pow 2)).congr_deriv ?_
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.star_def,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hpt (x : Sites n) (i : Fin 2) :
        HasDerivAt (fun s => diracDensity (Ψ s x i))
          (2 * (diracInner (Ψ t x i) (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x i)).im) t := by
      obtain ⟨h11, h12, h21, h22⟩ := hDyn t x i
      have d1 := ((hsq h11).add (hsq h12)).add ((hsq h21).add (hsq h22))
      have hEq : (fun s => diracDensity (Ψ s x i)) =
          fun s => (‖(Ψ s x i).1.1‖ ^ 2 + ‖(Ψ s x i).1.2‖ ^ 2) +
                   (‖(Ψ s x i).2.1‖ ^ 2 + ‖(Ψ s x i).2.2‖ ^ 2) := by funext s; rfl
      rw [hEq]
      refine d1.congr_deriv ?_
      have hImRe (z w' : ℂ) : (star z * (-Complex.I * w')).re = (star z * w').im := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im]; ring
      simp only [diracInner, pairInner, Complex.add_im, hImRe]; ring
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hpt x i).congr_deriv ?_
    have hstar :
        star (∑ x : Sites n, jrInner (Ψ t x) (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x)) =
          ∑ x : Sites n, jrInner (Ψ t x) (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x) := by
      rw [star_sum]
      have heq :
          (∑ x : Sites n, star (jrInner (Ψ t x) (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x))) =
          ∑ x : Sites n, jrInner (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x) (Ψ t x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [jrInner, star_sum, diracInner, star_add, pairInner_conj]
      rw [heq, ← curvedJrDiracH_hermitian m r gY (α t) (w t) (U t) (Φ t) (hΦ t)]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    have him0 : (∑ x : Sites n, jrInner (Ψ t x) (curvedJrDiracH m r gY (α t) (w t) (U t) (Φ t) (Ψ t) x)).im = 0 := by
      linarith
    simp only [jrInner, Complex.im_sum, ← Finset.mul_sum] at him0 ⊢
    linarith
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) u v

end CurvedJR

/-! ### 2. Relatywistyczne widmo Landaua–Zeemana, charakteryzacja `g = 2` i przesuw Wilsona (Etap 6B, Część I) -/

/-- Kwadrat relatywistycznej energii poziomu Landaua–Zeemana (`k_z = 0`, poziom `k : ℕ`, spin `s ∈ {-1, +1}`):
`E²(k, s) = m² + B (2 k + 1 - (g / 2) s)`. -/
def landauEnergySq (m B g : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  m ^ 2 + B * (2 * (k : ℝ) + 1 - (g / 2) * s)

/-- Efektywny czynnik żyromagnetyczny `g_eff` wyznaczany z najniższego poziomu Landaua `E_LLL` (Etap 6B, Część I):
`gEff m B E = 2 (1 - (E² - m²) / B)`. -/
def gEff (m B E : ℝ) : ℝ :=
  2 * (1 - (E ^ 2 - m ^ 2) / B)

/-- **Charakteryzacja `g = 2` przez najniższy poziom Landaua (`k = 0, s = +1`):**
dla `B ≠ 0` energia najniższego poziomu Landaua równa się dokładnie `m²` (zniesienie energii punktu
zerowego przez moment magnetyczny) WTEDY I TYLKO WTEDY, gdy `g = 2`. -/
theorem landau_lll_independent_of_B_iff_g_eq_two (m g : ℝ) {B : ℝ} (hB : B ≠ 0) :
    landauEnergySq m B g 0 1 = m ^ 2 ↔ g = 2 := by
  unfold landauEnergySq
  constructor
  · intro h
    have h0 : B * (1 - g / 2) = 0 := by
      simp only [Nat.cast_zero, mul_zero, zero_add, mul_one] at h
      linarith
    have h1 : 1 - g / 2 = 0 := (mul_eq_zero.mp h0).resolve_left hB
    linarith
  · rintro rfl
    simp

/-- **Charakteryzacja `g = 2` przez dokładną degenerację poziomów wzbudzonych (`E(0, -1) = E(1, +1)`):**
dla `B ≠ 0` poziomy `(k = 0, s = -1)` oraz `(k = 1, s = +1)` są ściśle zdegenerowane (`= m² + 2 B`)
WTEDY I TYLKO WTEDY, gdy `g = 2` (odpowiada testowi degeneracji `2e-16` w Części I Etapu 6B). -/
theorem landau_excited_degeneracy_iff_g_eq_two (m g : ℝ) {B : ℝ} (hB : B ≠ 0) :
    landauEnergySq m B g 0 (-1) = landauEnergySq m B g 1 1 ↔ g = 2 := by
  unfold landauEnergySq
  constructor
  · intro h
    have h0 : B * (g - 2) = 0 := by
      simp only [Nat.cast_zero, Nat.cast_one] at h
      linarith
    have h1 : g - 2 = 0 := (mul_eq_zero.mp h0).resolve_left hB
    linarith
  · rintro rfl
    push_cast
    ring

/-- **Falsyfikator odwrócenia pola `B ↦ -B`:** zmiana znaku pola magnetycznego dokładnie zamienia
poziomy o przeciwnym spinie `s ↦ -s`. -/
theorem landau_B_flip_swaps_spin (m B g : ℝ) (k : ℕ) (s : ℝ) :
    landauEnergySq m (-B) g k (-s) = m ^ 2 - B * (2 * (k : ℝ) + 1 + (g / 2) * s) ∧
    -- LZ-U (Fala 25, wykonawca): usunięty fałszywy człon `landauEnergySq m (-B) 2 0 (-1) = m ^ 2`
    -- (rozwija się do m² - 2B); kontrprzykład m = 0, B = 1 w Audit25_landauFlip_false.lean.
    (g = 2 → landauEnergySq m B 2 0 1 = m ^ 2) := by
  unfold landauEnergySq
  refine ⟨by ring, fun _ => by simp⟩

/-- **Dokładna algebraiczna formuła przesuwu Wilsona dla `gEff` (Etap 6B, Część I):**
dla najniższego poziomu Landaua przesuniętego przez człon Wilsona `E_W(h) = m + (r / 2) * h * B`
zachodzi dokładnie (przy `B ≠ 0`):
`2 - gEff m B (m + (r / 2) * h * B) = 2 * r * m * h + (r² / 2) * B * h²`. -/
theorem landau_g_eff_wilson_shift (m r h : ℝ) {B : ℝ} (hB : B ≠ 0) :
    2 - gEff m B (m + (r / 2) * h * B) = 2 * r * m * h + (r ^ 2 / 2) * B * h ^ 2 := by
  unfold gEff
  field_simp [hB]
  ring

/-- **Granica nachylenia przesuwu Wilsona `(2 - gEff) / h → 2 r m` przy `h → 0`:**
wyjaśnia bezpośrednio wynik `(2 - g) / h = 1,000` dla `r = 0,5, m = 1,0` z testu Części I 6B. -/
theorem landau_g_eff_wilson_slope (m r : ℝ) {B : ℝ} (hB : B ≠ 0) :
    Tendsto (fun h : ℝ => (2 - gEff m B (m + (r / 2) * h * B)) / h)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * r * m)) := by
  have hlin : Tendsto (fun h : ℝ => 2 * r * m + (r ^ 2 / 2) * B * h)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (2 * r * m + (r ^ 2 / 2) * B * 0)) :=
    (tendsto_const_nhds.add (tendsto_id.const_mul ((r ^ 2 / 2) * B))).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at hlin
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_ne : h ≠ 0 := hh
  rw [landau_g_eff_wilson_shift m r h hB]
  field_simp [hh_ne]

/-! ### 3. Domknięcie §5.5(a) i §5.5(c) z Raportu 86: globalna granica Bogomolnego i ogólna asymptotyka RN `o(x⁻²)` -/

/-- **Globalna całkowa granica Bogomolnego `1 ≤ E_tot` (czyli `E ≥ 4π v / g`, §5.5a raportu 86):**
dla DOWOLNEGO profilu `C¹` `(w, h)` na `(0, ∞)` przy `λ ≥ 0`, jeśli człon brzegowy spełnia warunki
topologiczne monopola `h(1/R)(1 - w(1/R)²) → 0` oraz `h(R)(1 - w(R)²) → 1`, a całka energii na `[1/R, R]`
zbiega do `E_tot`, to `1 ≤ E_tot`. -/
theorem bogomolny_global_ge_one {lam E_tot : ℝ} (hlam : 0 ≤ lam)
    {w w' h h' : ℝ → ℝ}
    (hw : ∀ r : ℝ, 0 < r → HasDerivAt w (w' r) r)
    (hh : ∀ r : ℝ, 0 < r → HasDerivAt h (h' r) r)
    (hw' : ∀ ε R : ℝ, 0 < ε → ε ≤ R → ContinuousOn w' (Set.Icc ε R))
    (hh' : ∀ ε R : ℝ, 0 < ε → ε ≤ R → ContinuousOn h' (Set.Icc ε R))
    (hZero : Tendsto (fun R : ℝ => h (1 / R) * (1 - (w (1 / R)) ^ 2)) atTop (nhds 0))
    (hInf : Tendsto (fun R : ℝ => h R * (1 - (w R) ^ 2)) atTop (nhds 1))
    (hEnergy : Tendsto (fun R : ℝ =>
      ∫ r in (1 / R)..R, (flatRadialEnergy r (w r) (w' r) (h r) (h' r) +
        (lam / 4 : ℝ) * r ^ 2 * ((h r) ^ 2 - 1) ^ 2)) atTop (nhds E_tot)) :
    1 ≤ E_tot := by
  have hDiff : Tendsto (fun R : ℝ => h R * (1 - (w R) ^ 2) - h (1 / R) * (1 - (w (1 / R)) ^ 2))
      atTop (nhds 1) := by
    simpa only [sub_zero] using hInf.sub hZero
  refine le_of_tendsto_of_tendsto hDiff hEnergy ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  have hε : 0 < 1 / R := div_pos one_pos (by linarith)
  have hle : 1 / R ≤ R := by rw [div_le_iff₀ (by linarith)]; nlinarith
  exact bogomolny_interval_integral_ge hlam hε hle
    (fun r hr => hw r (lt_of_lt_of_le hε hr.1))
    (fun r hr => hh r (lt_of_lt_of_le hε hr.1))
    (hw' (1 / R) R hε hle) (hh' (1 / R) R hε hle)

private lemma tendsto_const_div_pow_zero_f25 (a : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun x : ℝ => a / x ^ k) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)

/-- **Ogólna asymptotyka `γ_eff` dla dowolnych funkcji `ψ, χ` zgodnych z `rnPsi, rnChi` do `o(x⁻²)` (§5.5c raportu 86):**
usuwa zależność twierdzenia `rn_gamma_eff_asymptotic` z Fali 24 od jawnie uciętych definicji `rnPsi, rnChi`. -/
theorem rn_gamma_eff_asymptotic_general {m : ℝ} (hm : m ≠ 0) (αG Q c : ℝ)
    {ψ χ : ℝ → ℝ}
    (hψ : Tendsto (fun x : ℝ => x ^ 2 * (ψ x - rnPsi m αG Q c x)) atTop (nhds 0))
    (hχ : Tendsto (fun x : ℝ => x ^ 2 * (χ x - rnChi m αG Q c x)) atTop (nhds 0)) :
    Tendsto (fun x : ℝ => x * (((ψ x) ^ 2 - 1) / (1 - χ x / ψ x) - 1))
      atTop (nhds (3 * m / 4 + αG * (Q ^ 2 - c ^ 2) / (4 * m))) := by
  let ep : ℝ → ℝ := fun x => x ^ 2 * (ψ x - rnPsi m αG Q c x)
  let ec : ℝ → ℝ := fun x => x ^ 2 * (χ x - rnChi m αG Q c x)
  let S : ℝ := Q ^ 2 + c ^ 2
  have hrp_t : Tendsto (rnPsi m αG Q c) atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 + (m / 2) / x ^ 1 - (αG * S / 8) / x ^ 2) atTop (nhds 1) := by
      simpa only [add_zero, sub_zero] using
        (tendsto_const_nhds.add (tendsto_const_div_pow_zero_f25 (m / 2) (by norm_num : (1 : ℕ) ≠ 0))).sub
          (tendsto_const_div_pow_zero_f25 (αG * S / 8) (by norm_num : (2 : ℕ) ≠ 0))
    refine h1.congr fun x => by unfold rnPsi; dsimp only [S]; rw [pow_one, div_div, div_div]
  have hinv1 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ 1) atTop (nhds 0) :=
    tendsto_const_div_pow_zero_f25 1 (by norm_num)
  have hinv2 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ 2) atTop (nhds 0) :=
    tendsto_const_div_pow_zero_f25 1 (by norm_num)
  have hinv4 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ 4) atTop (nhds 0) :=
    tendsto_const_div_pow_zero_f25 1 (by norm_num)
  have hψ_t : Tendsto ψ atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => rnPsi m αG Q c x + ep x * (1 / x ^ 2)) atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using hrp_t.add (hψ.mul hinv2)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [ep]; field_simp [hx.ne']; ring
  have hden0_t : Tendsto (fun x : ℝ => x * (rnPsi m αG Q c x - rnChi m αG Q c x)) atTop (nhds m) := by
    have h1 : Tendsto (fun x : ℝ => m - (αG * Q ^ 2 / 2) / x ^ 1) atTop (nhds m) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub
        (tendsto_const_div_pow_zero_f25 (αG * Q ^ 2 / 2) (by norm_num : (1 : ℕ) ≠ 0))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    unfold rnPsi rnChi; field_simp [hx.ne']; ring
  have hden_t : Tendsto (fun x : ℝ => x * (ψ x - χ x)) atTop (nhds m) := by
    have h1 : Tendsto (fun x : ℝ => x * (rnPsi m αG Q c x - rnChi m αG Q c x) + (ep x - ec x) * (1 / x ^ 1))
        atTop (nhds m) := by
      simpa only [sub_self, mul_zero, add_zero] using hden0_t.add ((hψ.sub hχ).mul hinv1)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [ep, ec]; field_simp [hx.ne']; ring
  have hnum0_t :
      Tendsto (fun x : ℝ =>
        x ^ 2 * (((rnPsi m αG Q c x) ^ 2 - 1) * rnPsi m αG Q c x - (rnPsi m αG Q c x - rnChi m αG Q c x)))
        atTop (nhds ((3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4)) := by
    have hbase := (rn_gamma_eff_asymptotic hm αG Q c).mul hden0_t
    have hlim : (3 * m / 4 + αG * (Q ^ 2 - c ^ 2) / (4 * m)) * m =
        (3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4 := by field_simp [hm]
    rw [hlim] at hbase
    refine hbase.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
                    hrp_t.eventually_ne one_ne_zero,
                    hden0_t.eventually_ne hm] with x hx hrp_ne hden0_ne
    have hdiff_ne : rnPsi m αG Q c x - rnChi m αG Q c x ≠ 0 := by
      intro h0; apply hden0_ne; rw [h0, mul_zero]
    have h1m_ne : 1 - rnChi m αG Q c x / rnPsi m αG Q c x ≠ 0 := by
      rw [show 1 - rnChi m αG Q c x / rnPsi m αG Q c x =
        (rnPsi m αG Q c x - rnChi m αG Q c x) / rnPsi m αG Q c x by field_simp [hrp_ne]]
      exact div_ne_zero hdiff_ne hrp_ne
    field_simp [hx.ne', hrp_ne, h1m_ne]
  have hnum_t :
      Tendsto (fun x : ℝ => x ^ 2 * (((ψ x) ^ 2 - 1) * ψ x - (ψ x - χ x)))
        atTop (nhds ((3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4)) := by
    have hpert : Tendsto (fun x : ℝ =>
        (3 * (rnPsi m αG Q c x) ^ 2 - 2) * ep x +
        3 * rnPsi m αG Q c x * (ep x) ^ 2 * (1 / x ^ 2) +
        (ep x) ^ 3 * (1 / x ^ 4) + ec x) atTop (nhds 0) := by
      have p1 : Tendsto (fun x : ℝ => (3 * (rnPsi m αG Q c x) ^ 2 - 2) * ep x) atTop (nhds 0) := by
        simpa only [one_pow, mul_zero] using ((hrp_t.pow 2).const_mul 3 |>.sub tendsto_const_nhds).mul hψ
      have p2 : Tendsto (fun x : ℝ => 3 * rnPsi m αG Q c x * (ep x) ^ 2 * (1 / x ^ 2)) atTop (nhds 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
          ((hrp_t.const_mul 3).mul (hψ.pow 2)).mul hinv2
      have p3 : Tendsto (fun x : ℝ => (ep x) ^ 3 * (1 / x ^ 4)) atTop (nhds 0) := by
        simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] using (hψ.pow 3).mul hinv4
      simpa only [add_zero] using ((p1.add p2).add p3).add hχ
    have hsum : Tendsto (fun x : ℝ =>
        x ^ 2 * (((rnPsi m αG Q c x) ^ 2 - 1) * rnPsi m αG Q c x - (rnPsi m αG Q c x - rnChi m αG Q c x)) +
        ((3 * (rnPsi m αG Q c x) ^ 2 - 2) * ep x +
         3 * rnPsi m αG Q c x * (ep x) ^ 2 * (1 / x ^ 2) +
         (ep x) ^ 3 * (1 / x ^ 4) + ec x))
        atTop (nhds ((3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4)) := by
      simpa only [add_zero] using hnum0_t.add hpert
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [ep, ec]
    field_simp [hx.ne']
    ring
  have hq : Tendsto (fun x : ℝ =>
      (x ^ 2 * (((ψ x) ^ 2 - 1) * ψ x - (ψ x - χ x))) / (x * (ψ x - χ x)))
      atTop (nhds (3 * m / 4 + αG * (Q ^ 2 - c ^ 2) / (4 * m))) := by
    have hlim : ((3 * m ^ 2 + αG * (Q ^ 2 - c ^ 2)) / 4) / m =
        3 * m / 4 + αG * (Q ^ 2 - c ^ 2) / (4 * m) := by field_simp [hm]
    rw [← hlim]
    simpa only [Pi.div_def] using hnum_t.div hden_t hm
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
                  hψ_t.eventually_ne one_ne_zero,
                  hden_t.eventually_ne hm] with x hx hψ_ne hden_ne
  have hdiff_ne : ψ x - χ x ≠ 0 := by intro h0; apply hden_ne; rw [h0, mul_zero]
  have h1m_ne : 1 - χ x / ψ x ≠ 0 := by
    rw [show 1 - χ x / ψ x = (ψ x - χ x) / ψ x by field_simp [hψ_ne]]
    exact div_ne_zero hdiff_ne hψ_ne
  field_simp [hx.ne', hψ_ne, hdiff_ne, h1m_ne]

/-- **Ogólna asymptotyka `D(x) = (n_opt - 1) x / m` dla dowolnych `ψ, χ` zgodnych z `rnPsi, rnChi` do `o(x⁻²)` (§5.5c raportu 86).** -/
theorem rn_nopt_asymptotic_general {m : ℝ} (hm : m ≠ 0) (αG Q c : ℝ)
    {ψ χ : ℝ → ℝ}
    (hψ : Tendsto (fun x : ℝ => x ^ 2 * (ψ x - rnPsi m αG Q c x)) atTop (nhds 0))
    (hχ : Tendsto (fun x : ℝ => x ^ 2 * (χ x - rnChi m αG Q c x)) atTop (nhds 0)) :
    Tendsto (fun x : ℝ => x * (((ψ x) ^ 3 / χ x - 1) * x / m - 2))
      atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
  let ep : ℝ → ℝ := fun x => x ^ 2 * (ψ x - rnPsi m αG Q c x)
  let ec : ℝ → ℝ := fun x => x ^ 2 * (χ x - rnChi m αG Q c x)
  let S : ℝ := Q ^ 2 + c ^ 2
  have hrp_t : Tendsto (rnPsi m αG Q c) atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 + (m / 2) / x ^ 1 - (αG * S / 8) / x ^ 2) atTop (nhds 1) := by
      simpa only [add_zero, sub_zero] using
        (tendsto_const_nhds.add (tendsto_const_div_pow_zero_f25 (m / 2) (by norm_num : (1 : ℕ) ≠ 0))).sub
          (tendsto_const_div_pow_zero_f25 (αG * S / 8) (by norm_num : (2 : ℕ) ≠ 0))
    refine h1.congr fun x => by unfold rnPsi; dsimp only [S]; rw [pow_one, div_div, div_div]
  have hrc_t : Tendsto (rnChi m αG Q c) atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => 1 - (m / 2) / x ^ 1 + (αG * (3 * Q ^ 2 - c ^ 2) / 8) / x ^ 2) atTop (nhds 1) := by
      simpa only [sub_zero, add_zero] using
        (tendsto_const_nhds.sub (tendsto_const_div_pow_zero_f25 (m / 2) (by norm_num : (1 : ℕ) ≠ 0))).add
          (tendsto_const_div_pow_zero_f25 (αG * (3 * Q ^ 2 - c ^ 2) / 8) (by norm_num : (2 : ℕ) ≠ 0))
    refine h1.congr fun x => by unfold rnChi; rw [pow_one, div_div, div_div]
  have hinv1 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ 1) atTop (nhds 0) :=
    tendsto_const_div_pow_zero_f25 1 (by norm_num)
  have hinv2 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ 2) atTop (nhds 0) :=
    tendsto_const_div_pow_zero_f25 1 (by norm_num)
  have hinv4 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ 4) atTop (nhds 0) :=
    tendsto_const_div_pow_zero_f25 1 (by norm_num)
  have hχ_t : Tendsto χ atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => rnChi m αG Q c x + ec x * (1 / x ^ 2)) atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using hrc_t.add (hχ.mul hinv2)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [ec]; field_simp [hx.ne']; ring
  have hnum0_t :
      Tendsto (fun x : ℝ =>
        x * (((rnPsi m αG Q c x) ^ 3 - rnChi m αG Q c x) * x / m - 2 * rnChi m αG Q c x))
        atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
    have hbase : Tendsto (fun x : ℝ =>
        x * (((rnPsi m αG Q c x) ^ 3 / rnChi m αG Q c x - 1) * x / m - 2) * rnChi m αG Q c x)
        atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
      simpa only [mul_one] using (rn_nopt_asymptotic hm αG Q c).mul hrc_t
    refine hbase.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hrc_t.eventually_ne one_ne_zero] with x hx hrc_ne
    field_simp [hx.ne', hm, hrc_ne]
  have hnum_t :
      Tendsto (fun x : ℝ => x * (((ψ x) ^ 3 - χ x) * x / m - 2 * χ x))
        atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
    have hpert : Tendsto (fun x : ℝ =>
        (3 * (rnPsi m αG Q c x) ^ 2 * ep x +
         3 * rnPsi m αG Q c x * (ep x) ^ 2 * (1 / x ^ 2) +
         (ep x) ^ 3 * (1 / x ^ 4) - ec x) / m - 2 * ec x * (1 / x ^ 1)) atTop (nhds 0) := by
      have p1 : Tendsto (fun x : ℝ => 3 * (rnPsi m αG Q c x) ^ 2 * ep x) atTop (nhds 0) := by
        simpa only [one_pow, mul_zero] using ((hrp_t.pow 2).const_mul 3).mul hψ
      have p2 : Tendsto (fun x : ℝ => 3 * rnPsi m αG Q c x * (ep x) ^ 2 * (1 / x ^ 2)) atTop (nhds 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
          ((hrp_t.const_mul 3).mul (hψ.pow 2)).mul hinv2
      have p3 : Tendsto (fun x : ℝ => (ep x) ^ 3 * (1 / x ^ 4)) atTop (nhds 0) := by
        simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] using (hψ.pow 3).mul hinv4
      have p4 : Tendsto (fun x : ℝ => 2 * ec x * (1 / x ^ 1)) atTop (nhds 0) := by
        simpa only [mul_zero] using (hχ.const_mul 2).mul hinv1
      have hdiv_m := (((p1.add p2).add p3).sub hχ).div_const m
      simpa only [add_zero, sub_zero, zero_div] using hdiv_m.sub p4
    have hsum : Tendsto (fun x : ℝ =>
        x * (((rnPsi m αG Q c x) ^ 3 - rnChi m αG Q c x) * x / m - 2 * rnChi m αG Q c x) +
        ((3 * (rnPsi m αG Q c x) ^ 2 * ep x +
          3 * rnPsi m αG Q c x * (ep x) ^ 2 * (1 / x ^ 2) +
          (ep x) ^ 3 * (1 / x ^ 4) - ec x) / m - 2 * ec x * (1 / x ^ 1)))
        atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
      simpa only [add_zero] using hnum0_t.add hpert
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [ep, ec]
    field_simp [hx.ne', hm]
    ring
  have hq : Tendsto (fun x : ℝ => (x * (((ψ x) ^ 3 - χ x) * x / m - 2 * χ x)) / χ x)
      atTop (nhds (7 * m / 4 - αG * (3 * Q ^ 2 + c ^ 2) / (4 * m))) := by
    simpa only [Pi.div_def, div_one] using hnum_t.div hχ_t one_ne_zero
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hχ_t.eventually_ne one_ne_zero] with x hx hχ_ne
  field_simp [hx.ne', hm, hχ_ne]

#print axioms curvedJrDiracH_flat
#print axioms curvedJrDiracH_uniform_lapse
#print axioms curvedJrDiracH_hermitian
#print axioms curvedJrDiracH_su2_gauge_covariant
#print axioms curvedJr_norm_conserved
#print axioms landau_lll_independent_of_B_iff_g_eq_two
#print axioms landau_excited_degeneracy_iff_g_eq_two
#print axioms landau_B_flip_swaps_spin
#print axioms landau_g_eff_wilson_shift
#print axioms landau_g_eff_wilson_slope
#print axioms bogomolny_global_ge_one
#print axioms rn_gamma_eff_asymptotic_general
#print axioms rn_nopt_asymptotic_general

end SeedCore.L5_CurvedJRAndLandauG2

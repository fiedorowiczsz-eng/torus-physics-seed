import SeedCore.L5_JR3DSymmetriesAnd4DBeta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# SeedCore.L5_SUNConfinementAndOpticalMetric — Specjalizacja `SU(N)` dla 4D pętli Wilsona (normalizacja `1/N`, `β_Lean = β_std/(2N)`) oraz kinematyka metryki optycznej (opóźnienie Shapiro i podwojenie `γ = 1` vs `γ = 0`)

Fala 16, Moduł 2 — domyka formalnie szczegóły Etapu 3B z `53_RAPORT_FALA15_U1_JR3D_MC4D.txt` (§5.4)
oraz kładzie czystą, uczciwą bazę kinematyczną pod Kryterium 27 (Blok 2B):

1. **Specjalizacja 4D euklidesowej kraty cechowania do `SU(N)` (`det = 1`) i normalizacja `1/N` (§5.4):**
   - `IsSUNMat M := IsUnitaryMat M ∧ Matrix.det M = 1`.
   - `gaugeTransform4_isSUN`, `transport4_isSUN`, `wilsonLoop4_isSUN`: zamkniętość `SU(N)` na lokalne
     transformacje cechowania i dowolne 4D pętle czasoprzestrzenne `W(R, T)`.
   - `wilsonLoopNorm4 U μ ν R T x := wilsonLoopObs4 U μ ν R T x / (N : ℝ)` (standardowa obserwabla `∈ [-1, 1]`).
   - **`wilsonLoopNorm4_gauge_invariant`**, **`wilsonLoopNorm4_abs_le_one`**.
   - **`wilsonAction4_eq_twoN_mul_std`**: ścisły dowód `S_Lean = 2 N · S_std` w zapisie ze znormalizowaną
     plakietką `1 - (1/N) Re Tr P` (bezpośrednio dający `β_Lean = β_std / (2N)`).
   - **`creutzRatio_scale_invariant`**: przeskalowanie `W ↦ c · W` (`c > 0`, w tym `c = 1/N`) nie zmienia ilorazu Creutza.
2. **Kinematyka izotropowej metryki optycznej (opóźnienie Shapiro i podwojenie `γ = 1` vs `γ = 0`, Blok 2B):**
   - `opticalIndex γ Φ := Real.sqrt ((1 - 2 * γ * Φ) / (1 + 2 * Φ))` oraz
     `opticalSpeed γ Φ := (opticalIndex γ Φ)⁻¹`.
   - **`opticalSpeed_lt_one`**: w studni potencjału `-1/2 < Φ < 0` przy `0 ≤ γ` światło ściśle zwalnia
     (`opticalSpeed γ Φ < 1`, czyli `1 < opticalIndex γ Φ` — opóźnienie Shapiro).
   - **`opticalIndex_hasDerivAt_zero`**: ścisła pochodna pierwszorzędowa w `Φ = 0` wynosi `-(1 + γ)`.
   - **`opticalIndex_gr_double_scalar`**: czułość ugięcia dla pełnego `SL(2,ℂ)`/OTW (`γ = 1`, pochodna `-2`)
     jest ściśle dwukrotnie większa niż dla czystego skalara BPS (`γ = 0`, pochodna `-1`).
   - Uwaga metodologiczna: część 2 formalizuje wyłącznie kinematykę metryki optycznej przy zadanym parametrze `γ`;
     dynamiczne wyprowadzenie `γ = 1` z równań ruchu na kracie pozostaje otwartym zadaniem kolejnego etapu.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_SUNConfinementAndOpticalMetric

open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_WilsonLoopsAndConfinementBase
open SeedCore.L5_Euclidean4DWilsonMC
open SeedCore.L5_JR3DSymmetriesAnd4DBeta
open Matrix
open scoped BigOperators

/-! ### 1. Specjalizacja `SU(N)` (`det = 1`) i znormalizowana pętla Wilsona `(1/N) Re Tr W` -/

/-- Warunek przynależności do specjalnej grupy unitarnej `SU(N)`. -/
def IsSUNMat {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsUnitaryMat M ∧ Matrix.det M = 1

theorem isSUNMat_one {N : ℕ} : IsSUNMat (1 : Matrix (Fin N) (Fin N) ℂ) :=
  ⟨isUnitaryMat_one N, Matrix.det_one⟩

theorem isSUNMat_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsSUNMat A) (hB : IsSUNMat B) : IsSUNMat (A * B) :=
  ⟨isUnitaryMat_mul hA.1 hB.1, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩

theorem isSUNMat_conjTranspose {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : IsSUNMat A) : IsSUNMat Aᴴ :=
  ⟨isUnitaryMat_conjTranspose hA.1, by
    rw [Matrix.det_conjTranspose, hA.2, star_one]⟩

section Lattice4SUN
variable {n : Fin 4 → ℕ} [∀ μ, NeZero (n μ)]

theorem gaugeTransform4_isSUN {N : ℕ} {G : Gauge4 n N} (hG : ∀ y, IsSUNMat (G y))
    {U : Links4 n N} (hU : ∀ ρ y, IsSUNMat (U ρ y)) (μ : Fin 4) (x : Sites4 n) :
    IsSUNMat (gaugeTransform4 G U μ x) :=
  isSUNMat_mul (isSUNMat_mul (hG x) (hU μ x)) (isSUNMat_conjTranspose (hG (after4 μ x)))

theorem transport4_isSUN {N : ℕ} {U : Links4 n N} (hU : ∀ ρ y, IsSUNMat (U ρ y))
    (μ : Fin 4) (k : ℕ) (x : Sites4 n) :
    IsSUNMat (transport4 U μ k x) := by
  induction k with
  | zero => exact isSUNMat_one
  | succ k ih => exact isSUNMat_mul ih (hU μ (shift4 μ k x))

/-- Każda 4D pętla Wilsona w polu `SU(N)` leży w `SU(N)` (`det = 1`). -/
theorem wilsonLoop4_isSUN {N : ℕ} {U : Links4 n N} (hU : ∀ ρ y, IsSUNMat (U ρ y))
    (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    IsSUNMat (wilsonLoop4 U μ ν R T x) :=
  isSUNMat_mul
    (isSUNMat_mul
      (isSUNMat_mul (transport4_isSUN hU μ R x) (transport4_isSUN hU ν T (shift4 μ R x)))
      (isSUNMat_conjTranspose (transport4_isSUN hU μ R (shift4 ν T x))))
    (isSUNMat_conjTranspose (transport4_isSUN hU ν T x))

/-- Znormalizowana obserwabla 4D pętli Wilsona `(1 / N) Re Tr W_{μν}(R, T, x)` (konwencja MC `∈ [-1, 1]`). -/
def wilsonLoopNorm4 {N : ℕ} (U : Links4 n N) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) : ℝ :=
  wilsonLoopObs4 U μ ν R T x / (N : ℝ)

theorem wilsonLoopNorm4_gauge_invariant {N : ℕ} (G : Gauge4 n N) (hG : ∀ y, IsUnitaryMat (G y))
    (U : Links4 n N) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    wilsonLoopNorm4 (gaugeTransform4 G U) μ ν R T x = wilsonLoopNorm4 U μ ν R T x := by
  unfold wilsonLoopNorm4
  rw [wilsonLoopObs4_gauge_invariant G hG U μ ν R T x]

theorem wilsonLoopNorm4_abs_le_one {N : ℕ} (hN : 0 < N) {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    |wilsonLoopNorm4 U μ ν R T x| ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold wilsonLoopNorm4
  rw [abs_div, abs_of_pos hNpos, div_le_one hNpos]
  exact wilsonLoopObs4_abs_le hU μ ν R T x

/-- **Dokładna relacja normalizacji `S_Lean = 2 N · S_std` (stąd `β_Lean = β_std / (2N) = 1 / g²`):**
wyraża `wilsonAction4 U` bezpośrednio przez standardowe działanie znormalizowane `1 - (1/N) Re Tr P`
sumowane po parach nieuporządkowanych `μ < ν`. -/
theorem wilsonAction4_eq_twoN_mul_std {N : ℕ} (hN : 0 < N) {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) :
    wilsonAction4 U =
      (2 * (N : ℝ)) * ∑ x : Sites4 n, ∑ μ : Fin 4,
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
          (1 - wilsonLoopNorm4 U μ ν 1 1 x) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [wilsonAction4_eq_two_mul_upper hU, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  unfold plaquetteAction4 wilsonLoopNorm4
  field_simp [hNne]

end Lattice4SUN

/-- **Niezmienniczość skalowania ilorazu Creutza (`W ↦ c · W` dla `c > 0`, w szczególności `c = 1/N`):**
dzielenie średnich pętli przez wymiar grupy `N` nie zmienia ilorazu Creutza `χ(R, T)`. -/
theorem creutzRatio_scale_invariant (W : ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 < c) (R T : ℕ) :
    creutzRatio (fun r t => c * W r t) R T = creutzRatio W R T := by
  have hcne : c ≠ 0 := hc.ne'
  unfold creutzRatio
  congr 2
  have hnum : (c * W (R + 1) (T + 1)) * (c * W R T) = (c * c) * (W (R + 1) (T + 1) * W R T) := by ring
  have hden : (c * W (R + 1) T) * (c * W R (T + 1)) = (c * c) * (W (R + 1) T * W R (T + 1)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hcne hcne)]

/-! ### 2. Kinematyka izotropowej metryki optycznej: opóźnienie Shapiro i podwojenie `γ = 1` vs `γ = 0` -/

/-- Współczynnik załamania Fermata dla izotropowej metryki
`ds² = -(1 + 2 Φ) dt² + (1 - 2 γ Φ) dx²`: `n_opt(γ, Φ) = √((1 - 2 γ Φ) / (1 + 2 Φ))`. -/
def opticalIndex (γ Φ : ℝ) : ℝ :=
  Real.sqrt ((1 - 2 * γ * Φ) / (1 + 2 * Φ))

/-- Efektywna prędkość współrzędnościowa światła `c_eff(γ, Φ) = 1 / n_opt(γ, Φ)`. -/
def opticalSpeed (γ Φ : ℝ) : ℝ :=
  (opticalIndex γ Φ)⁻¹

/-- **Opóźnienie Shapiro (spowolnienie światła w studni potencjału grawitacyjnego):**
dla `-1/2 < Φ < 0` oraz `0 ≤ γ` zachodzi ściśle `1 < opticalIndex γ Φ` oraz `opticalSpeed γ Φ < 1`. -/
theorem opticalSpeed_lt_one {γ Φ : ℝ} (hγ : 0 ≤ γ) (hΦlo : -(1 / 2 : ℝ) < Φ) (hΦneg : Φ < 0) :
    1 < opticalIndex γ Φ ∧ 0 < opticalSpeed γ Φ ∧ opticalSpeed γ Φ < 1 := by
  have hden : 0 < 1 + 2 * Φ := by linarith
  have hnum_gt : 1 + 2 * Φ < 1 - 2 * γ * Φ := by nlinarith
  have hfrac_gt : 1 < (1 - 2 * γ * Φ) / (1 + 2 * Φ) := (one_lt_div hden).mpr hnum_gt
  have hidx_gt : 1 < opticalIndex γ Φ := by
    unfold opticalIndex
    have h := Real.sqrt_lt_sqrt zero_le_one hfrac_gt
    rwa [Real.sqrt_one] at h
  have hidx_pos : 0 < opticalIndex γ Φ := by linarith
  refine ⟨hidx_gt, inv_pos.mpr hidx_pos, ?_⟩
  unfold opticalSpeed
  exact inv_lt_one_of_one_lt₀ hidx_gt

/-- **Dokładna pierwsza pochodna współczynnika załamania w słabym polu `Φ = 0`:**
`d/dΦ [opticalIndex γ Φ]|_{Φ = 0} = -(1 + γ)`. -/
theorem opticalIndex_hasDerivAt_zero (γ : ℝ) :
    HasDerivAt (opticalIndex γ) (-(1 + γ)) 0 := by
  have hnum : HasDerivAt (fun Φ : ℝ => 1 - 2 * γ * Φ) (-(2 * γ)) 0 := by
    have h1 : HasDerivAt (fun Φ : ℝ => 2 * γ * Φ) (2 * γ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * γ)
    exact h1.const_sub 1
  have hden : HasDerivAt (fun Φ : ℝ => 1 + 2 * Φ) 2 0 := by
    have h1 : HasDerivAt (fun Φ : ℝ => 2 * Φ) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    exact h1.const_add 1
  have hdiv : HasDerivAt (fun Φ : ℝ => (1 - 2 * γ * Φ) / (1 + 2 * Φ)) (-(2 * (1 + γ))) 0 := by
    have hd := hnum.div hden (by norm_num : (1 : ℝ) + 2 * 0 ≠ 0)
    refine hd.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun Φ : ℝ => Real.sqrt ((1 - 2 * γ * Φ) / (1 + 2 * Φ)))
      ((-(2 * (1 + γ))) / (2 * Real.sqrt ((1 - 2 * γ * 0) / (1 + 2 * 0)))) 0 :=
    hdiv.sqrt (by norm_num : (1 - 2 * γ * (0 : ℝ)) / (1 + 2 * 0) ≠ 0)
  refine hsqrt.congr_deriv ?_
  norm_num
  ring

/-- **Podwojenie czułości ugięcia światła (`γ = 1` vs `γ = 0`):**
w słabym polu pełna metryka OTW/`SL(2,ℂ)` (`γ = 1`) ma pochodną `-2`, czyli dokładnie dwukrotnie większą
niż czysto skalarna granica BPS (`γ = 0`, pochodna `-1`) — skąd stosunek kątów ugięcia `4GM/b` do `2GM/b` wynosi `2`. -/
theorem opticalIndex_gr_double_scalar :
    HasDerivAt (opticalIndex 1) (-2) 0 ∧
    HasDerivAt (opticalIndex 0) (-1) 0 := by
  refine ⟨?_, ?_⟩
  · convert opticalIndex_hasDerivAt_zero 1 using 1
    norm_num
  · simpa using opticalIndex_hasDerivAt_zero 0

#print axioms isSUNMat_one
#print axioms isSUNMat_mul
#print axioms isSUNMat_conjTranspose
#print axioms gaugeTransform4_isSUN
#print axioms transport4_isSUN
#print axioms wilsonLoop4_isSUN
#print axioms wilsonLoopNorm4_gauge_invariant
#print axioms wilsonLoopNorm4_abs_le_one
#print axioms wilsonAction4_eq_twoN_mul_std
#print axioms creutzRatio_scale_invariant
#print axioms opticalSpeed_lt_one
#print axioms opticalIndex_hasDerivAt_zero
#print axioms opticalIndex_gr_double_scalar

end SeedCore.L5_SUNConfinementAndOpticalMetric

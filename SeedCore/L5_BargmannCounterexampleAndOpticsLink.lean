import SeedCore.L5_BargmannChargeAndTwistedJR
import SeedCore.L5_WeakFieldOpticsIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# SeedCore.L5_BargmannCounterexampleAndOpticsLink — Kontrprzykład niecałkowitości ładunku Bargmanna poza `he`, most `opticalIndex ↔ weakOpticalIndex` (`IsLittleO`), przypadek Nordströma (`γ = -1`) oraz całka po całej prostej `ℝ`

Fala 18, Moduł 1 — zamyka wszystkie trzy punkty otwarte §5.4(a), §5.4(b) i §5.4(c) z `61_RAPORT_FALA17_BARGMANN_TWISTEDJR_OPTICS.txt`:

1. **Ostrość założenia `he` dla ładunku Bargmanna z obu stron (§5.4a):**
   - Jawny świadek `bargmannNonIntWitness : Sites torus3 → SeedPair` (tylko 4 nietrywialne wierzchołki na `3×3×3`,
     z `u 0 = (0, 0)` i `U ≡ 1`), dla którego `bargmannMonopoleCharge (fun _ _ => 1) bargmannNonIntWitness 0 = -(1 / 4)`.
   - `exists_bargmannMonopoleCharge_nonInt`: formalny dowód, że poza hipotezą nieznikania iloczynów krawędziowych `he`
     ładunek Bargmanna nie musi być liczbą całkowitą.
2. **Formalny most `opticalIndex ↔ weakOpticalIndex` oraz pełny słownik PPN (§5.4b i §5.3):**
   - `weakOpticalIndex_eq_tangent`: `weakOpticalIndex γ GM r = opticalIndex γ 0 + (-(1 + γ)) * (-GM / r)`.
   - `opticalIndex_sub_linear_isLittleO`: dokładne rozwinięcie pierwszego rzędu `IsLittleO` w `Φ = 0`:
     `(fun Φ => opticalIndex γ Φ - (1 - (1 + γ) * Φ)) =o[nhds 0] id`.
   - `nordstrom_zero_deflection_and_shapiro`: dla konforemnie płaskiej teorii skalarnej Nordströma (`γ = -1`)
     zarówno ugięcie jak i opóźnienie Shapiro wynoszą dokładnie `0`
     (porządkując słownik PPN: `γ = 1` OTW `4GM/b`, `γ = 0` Soldner / zaburzenie samego `g₀₀` `2GM/b`, `γ = -1` Nordström `0`).
3. **Całka Lebesgue'a po całej prostej `ℝ` oraz przybliżenie Borna równania promienia (§5.4c):**
   - `deflectionIntegrand_integrable`: całkowalność `deflectionIntegrand γ GM b` na całym `ℝ` dla `0 < b`.
   - `deflection_integral_univ`: `∫ x : ℝ, deflectionIntegrand γ GM b x = 2 * (1 + γ) * GM / b`.
   - `paraxial_born_ray_deflection`: dla przyosiowego równania promienia `y''(x) = -deflectionIntegrand γ GM b x`
     całkowita zmiana nachylenia na `[-L, L]` wynosi dokładnie `y' L - y' (-L) = -deflectionIntegral γ GM b L`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_BargmannCounterexampleAndOpticsLink

open Real Filter MeasureTheory intervalIntegral Asymptotics
open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_MonopoleBianchiBridge
open SeedCore.L5_THooftProjectionAndDirac1D
open SeedCore.L5_BargmannPhaseAndBlochFiber
open SeedCore.L5_BargmannChargeAndTwistedJR
open SeedCore.L5_SUNConfinementAndOpticalMetric
open SeedCore.L5_WeakFieldOpticsIntegrals
open Matrix

/-! ### 1. Kontrprzykład niecałkowitości ładunku Bargmanna poza założeniem `he` (§5.4a) -/

/-- Jawne pole spinorowe na `3×3×3` łamiące `he` (`u 0 = (0, 0)` oraz ortogonalny wierzchołek `(1,1,1)`),
dla którego `bargmannMonopoleCharge (fun _ _ => 1) bargmannNonIntWitness 0 = -(1 / 4)`. -/
def bargmannNonIntWitness (x : Sites torus3) : SeedPair :=
  if (x 0).val = 0 ∧ (x 1).val = 0 ∧ (x 2).val = 0 then (0, 0)
  else if (x 0).val = 1 ∧ (x 1).val = 0 ∧ (x 2).val = 0 then (1, 1)
  else if (x 0).val = 1 ∧ (x 1).val = 1 ∧ (x 2).val = 0 then (1, -1 + Complex.I)
  else if (x 0).val = 1 ∧ (x 1).val = 1 ∧ (x 2).val = 1 then (0, 1)
  else (1, 0)

private lemma blochProj_zero_pair : blochProj (0, 0) = !![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] := by
  have hn : normSq (0, 0) = 0 := by rw [normSq_re_im]; norm_num
  unfold blochProj
  rw [blochHiggs_explicit, hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma blochProj_e0 : blochProj (1, 0) = !![(1 : ℂ), 0; 0, 0] := by
  have hn : normSq (1, 0) = 1 := by rw [normSq_re_im]; norm_num
  unfold blochProj
  rw [blochHiggs_explicit, hn]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private lemma blochProj_e1 : blochProj (0, 1) = !![(0 : ℂ), 0; 0, 1] := by
  have hn : normSq (0, 1) = 1 := by rw [normSq_re_im]; norm_num
  unfold blochProj
  rw [blochHiggs_explicit, hn]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private lemma blochProj_one_one :
    blochProj (1, 1) = !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)] := by
  have hn : normSq (1, 1) = 2 := by rw [normSq_re_im]; norm_num
  unfold blochProj
  rw [blochHiggs_explicit, hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma blochProj_one_m1I :
    blochProj (1, -1 + Complex.I) =
      !![(1 / 3 : ℂ), (-1 - Complex.I) / 3; (-1 + Complex.I) / 3, (2 / 3 : ℂ)] := by
  have hn : normSq (1, -1 + Complex.I) = 3 := by
    rw [normSq_re_im]; simp; norm_num
  unfold blochProj
  rw [blochHiggs_explicit, hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.conj_I] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Na świadku `bargmannNonIntWitness` przy `U ≡ 1` ładunek Bargmanna w komórce `0` wynosi dokładnie `-1/4`. -/
theorem bargmannMonopoleCharge_nonIntWitness :
    bargmannMonopoleCharge (fun _ _ => (1 : Mat2)) bargmannNonIntWitness (0 : Sites torus3) =
      -(1 / 4 : ℝ) := by
  have hW : ∀ (x : Sites torus3) (i j k : ℕ), (x 0).val = i → (x 1).val = j → (x 2).val = k →
      bargmannNonIntWitness x =
        if i = 0 ∧ j = 0 ∧ k = 0 then (0, 0)
        else if i = 1 ∧ j = 0 ∧ k = 0 then (1, 1)
        else if i = 1 ∧ j = 1 ∧ k = 0 then (1, -1 + Complex.I)
        else if i = 1 ∧ j = 1 ∧ k = 1 then (0, 1)
        else (1, 0) := by
    intro x i j k h0 h1 h2
    unfold bargmannNonIntWitness
    rw [h0, h1, h2]
  have h12_a0 : tHooftPlaquetteTrace (fun _ _ => (1 : Mat2)) bargmannNonIntWitness 1 2
      (after 0 (0 : Sites torus3)) = 0 := by
    have s0 : bargmannNonIntWitness (after 0 (0 : Sites torus3)) = (1, 1) := by
      rw [hW (after 0 (0 : Sites torus3)) 1 0 0 (by decide) (by decide) (by decide)]
      norm_num
    have s1 : bargmannNonIntWitness (after 1 (after 0 (0 : Sites torus3))) = (1, -1 + Complex.I) := by
      rw [hW (after 1 (after 0 (0 : Sites torus3))) 1 1 0 (by decide) (by decide) (by decide)]
      norm_num
    have s2 : bargmannNonIntWitness (after 1 (after 2 (after 0 (0 : Sites torus3)))) = (0, 1) := by
      rw [hW (after 1 (after 2 (after 0 (0 : Sites torus3)))) 1 1 1 (by decide) (by decide) (by decide)]
      norm_num
    have s3 : bargmannNonIntWitness (after 2 (after 0 (0 : Sites torus3))) = (1, 0) := by
      rw [hW (after 2 (after 0 (0 : Sites torus3))) 1 0 1 (by decide) (by decide) (by decide)]
      norm_num
    unfold tHooftPlaquetteTrace
    simp only [Matrix.mul_one, Matrix.conjTranspose_one]
    rw [s0, s1, s2, s3, blochProj_one_one, blochProj_one_m1I, blochProj_e1, blochProj_e0]
    simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    ring_nf
  have h12_0 : tHooftPlaquetteTrace (fun _ _ => (1 : Mat2)) bargmannNonIntWitness 1 2
      (0 : Sites torus3) = ((1 / 2 : ℝ) : ℂ) := by
    have s0 : bargmannNonIntWitness (0 : Sites torus3) = (0, 0) := by
      rw [hW (0 : Sites torus3) 0 0 0 (by decide) (by decide) (by decide)]
      norm_num
    have s1 : bargmannNonIntWitness (after 1 (0 : Sites torus3)) = (1, 0) := by
      rw [hW (after 1 (0 : Sites torus3)) 0 1 0 (by decide) (by decide) (by decide)]
      norm_num
    have s2 : bargmannNonIntWitness (after 1 (after 2 (0 : Sites torus3))) = (1, 0) := by
      rw [hW (after 1 (after 2 (0 : Sites torus3))) 0 1 1 (by decide) (by decide) (by decide)]
      norm_num
    have s3 : bargmannNonIntWitness (after 2 (0 : Sites torus3)) = (1, 0) := by
      rw [hW (after 2 (0 : Sites torus3)) 0 0 1 (by decide) (by decide) (by decide)]
      norm_num
    unfold tHooftPlaquetteTrace
    simp only [Matrix.mul_one, Matrix.conjTranspose_one]
    rw [s0, s1, s2, s3, blochProj_zero_pair, blochProj_e0]
    simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    push_cast
    ring_nf
  have h20_a1 : tHooftPlaquetteTrace (fun _ _ => (1 : Mat2)) bargmannNonIntWitness 2 0
      (after 1 (0 : Sites torus3)) = 0 := by
    have s0 : bargmannNonIntWitness (after 1 (0 : Sites torus3)) = (1, 0) := by
      rw [hW (after 1 (0 : Sites torus3)) 0 1 0 (by decide) (by decide) (by decide)]
      norm_num
    have s1 : bargmannNonIntWitness (after 2 (after 1 (0 : Sites torus3))) = (1, 0) := by
      rw [hW (after 2 (after 1 (0 : Sites torus3))) 0 1 1 (by decide) (by decide) (by decide)]
      norm_num
    have s2 : bargmannNonIntWitness (after 2 (after 0 (after 1 (0 : Sites torus3)))) = (0, 1) := by
      rw [hW (after 2 (after 0 (after 1 (0 : Sites torus3)))) 1 1 1 (by decide) (by decide) (by decide)]
      norm_num
    have s3 : bargmannNonIntWitness (after 0 (after 1 (0 : Sites torus3))) = (1, -1 + Complex.I) := by
      rw [hW (after 0 (after 1 (0 : Sites torus3))) 1 1 0 (by decide) (by decide) (by decide)]
      norm_num
    unfold tHooftPlaquetteTrace
    simp only [Matrix.mul_one, Matrix.conjTranspose_one]
    rw [s0, s1, s2, s3, blochProj_e0, blochProj_e1, blochProj_one_m1I]
    simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    ring_nf
  have h20_0 : tHooftPlaquetteTrace (fun _ _ => (1 : Mat2)) bargmannNonIntWitness 2 0
      (0 : Sites torus3) = ((1 / 4 : ℝ) : ℂ) := by
    have s0 : bargmannNonIntWitness (0 : Sites torus3) = (0, 0) := by
      rw [hW (0 : Sites torus3) 0 0 0 (by decide) (by decide) (by decide)]
      norm_num
    have s1 : bargmannNonIntWitness (after 2 (0 : Sites torus3)) = (1, 0) := by
      rw [hW (after 2 (0 : Sites torus3)) 0 0 1 (by decide) (by decide) (by decide)]
      norm_num
    have s2 : bargmannNonIntWitness (after 2 (after 0 (0 : Sites torus3))) = (1, 0) := by
      rw [hW (after 2 (after 0 (0 : Sites torus3))) 1 0 1 (by decide) (by decide) (by decide)]
      norm_num
    have s3 : bargmannNonIntWitness (after 0 (0 : Sites torus3)) = (1, 1) := by
      rw [hW (after 0 (0 : Sites torus3)) 1 0 0 (by decide) (by decide) (by decide)]
      norm_num
    unfold tHooftPlaquetteTrace
    simp only [Matrix.mul_one, Matrix.conjTranspose_one]
    rw [s0, s1, s2, s3, blochProj_zero_pair, blochProj_e0, blochProj_one_one]
    simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    push_cast
    ring_nf
  have h01_a2 : tHooftPlaquetteTrace (fun _ _ => (1 : Mat2)) bargmannNonIntWitness 0 1
      (after 2 (0 : Sites torus3)) = 0 := by
    have s0 : bargmannNonIntWitness (after 2 (0 : Sites torus3)) = (1, 0) := by
      rw [hW (after 2 (0 : Sites torus3)) 0 0 1 (by decide) (by decide) (by decide)]
      norm_num
    have s1 : bargmannNonIntWitness (after 0 (after 2 (0 : Sites torus3))) = (1, 0) := by
      rw [hW (after 0 (after 2 (0 : Sites torus3))) 1 0 1 (by decide) (by decide) (by decide)]
      norm_num
    have s2 : bargmannNonIntWitness (after 0 (after 1 (after 2 (0 : Sites torus3)))) = (0, 1) := by
      rw [hW (after 0 (after 1 (after 2 (0 : Sites torus3)))) 1 1 1 (by decide) (by decide) (by decide)]
      norm_num
    have s3 : bargmannNonIntWitness (after 1 (after 2 (0 : Sites torus3))) = (1, 0) := by
      rw [hW (after 1 (after 2 (0 : Sites torus3))) 0 1 1 (by decide) (by decide) (by decide)]
      norm_num
    unfold tHooftPlaquetteTrace
    simp only [Matrix.mul_one, Matrix.conjTranspose_one]
    rw [s0, s1, s2, s3, blochProj_e0, blochProj_e1]
    simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    ring_nf
  have h01_0 : tHooftPlaquetteTrace (fun _ _ => (1 : Mat2)) bargmannNonIntWitness 0 1
      (0 : Sites torus3) = ((1 / 12 : ℝ) : ℂ) * Complex.I := by
    have s0 : bargmannNonIntWitness (0 : Sites torus3) = (0, 0) := by
      rw [hW (0 : Sites torus3) 0 0 0 (by decide) (by decide) (by decide)]
      norm_num
    have s1 : bargmannNonIntWitness (after 0 (0 : Sites torus3)) = (1, 1) := by
      rw [hW (after 0 (0 : Sites torus3)) 1 0 0 (by decide) (by decide) (by decide)]
      norm_num
    have s2 : bargmannNonIntWitness (after 0 (after 1 (0 : Sites torus3))) = (1, -1 + Complex.I) := by
      rw [hW (after 0 (after 1 (0 : Sites torus3))) 1 1 0 (by decide) (by decide) (by decide)]
      norm_num
    have s3 : bargmannNonIntWitness (after 1 (0 : Sites torus3)) = (1, 0) := by
      rw [hW (after 1 (0 : Sites torus3)) 0 1 0 (by decide) (by decide) (by decide)]
      norm_num
    unfold tHooftPlaquetteTrace
    simp only [Matrix.mul_one, Matrix.conjTranspose_one]
    rw [s0, s1, s2, s3, blochProj_zero_pair, blochProj_one_one, blochProj_one_m1I, blochProj_e0]
    simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
    push_cast
    ring_nf
  have ha01_0 : Complex.arg (((1 / 12 : ℝ) : ℂ) * Complex.I) = Real.pi / 2 := by
    rw [Complex.arg_eq_pi_div_two_iff]
    refine ⟨by simp, by simp⟩
  unfold bargmannMonopoleCharge
  rw [h12_a0, h12_0, h20_a1, h20_0, h01_a2, h01_0,
      Complex.arg_zero, Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), ha01_0]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- **Formalny kontrprzykład niecałkowitości ładunku Bargmanna poza hipotezą `he` (§5.4a):**
domyka granicę założenia `he` z obu stron (`he ⇒ Q ∈ ℤ`, a bez `he` może być `Q = -1/4 ∉ ℤ`). -/
theorem exists_bargmannMonopoleCharge_nonInt :
    ∃ (U : NonAbelianLinks torus3 2) (u : Sites torus3 → SeedPair) (x : Sites torus3),
      ¬ ∃ m : ℤ, bargmannMonopoleCharge U u x = m := by
  refine ⟨fun _ _ => (1 : Mat2), bargmannNonIntWitness, (0 : Sites torus3), ?_⟩
  rw [bargmannMonopoleCharge_nonIntWitness]
  rintro ⟨m, hm⟩
  have h4 : ((4 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h4z : (4 * m : ℤ) = -1 := by exact_mod_cast h4
  omega

/-! ### 2. Formalny most `opticalIndex ↔ weakOpticalIndex` i przypadek Nordströma (`γ = -1`) -/

/-- `weakOpticalIndex γ GM r` jest dokładnie styczną pierwszego rzędu funkcji `opticalIndex γ` w `Φ = 0`
wyliczoną w punkcie `Φ = -GM / r`. -/
theorem weakOpticalIndex_eq_tangent (γ GM r : ℝ) :
    weakOpticalIndex γ GM r = opticalIndex γ 0 + (-(1 + γ)) * (-GM / r) := by
  unfold weakOpticalIndex opticalIndex
  norm_num
  ring

/-- **Ścisły most asymptotyczny `IsLittleO` między pełną metryką optyczną `opticalIndex` a przybliżeniem słabego pola:**
`opticalIndex γ Φ - (1 - (1 + γ) * Φ) = o(Φ)` przy `Φ → 0`. -/
theorem opticalIndex_sub_linear_isLittleO (γ : ℝ) :
    (fun Φ : ℝ => opticalIndex γ Φ - (1 - (1 + γ) * Φ)) =o[nhds 0] (id : ℝ → ℝ) := by
  have h0 : opticalIndex γ 0 = 1 := by unfold opticalIndex; norm_num
  have hlo := (opticalIndex_hasDerivAt_zero γ).isLittleO
  have hEq : (fun Φ : ℝ => opticalIndex γ Φ - opticalIndex γ 0 - (Φ - 0) • (-(1 + γ))) =
      fun Φ : ℝ => opticalIndex γ Φ - (1 - (1 + γ) * Φ) := by
    funext Φ
    rw [h0]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hId : (fun Φ : ℝ => Φ - (0 : ℝ)) = (id : ℝ → ℝ) := by
    funext Φ; simp
  simpa only [hEq, hId] using hlo

/-- **Przypadek konforemnie płaskiej teorii skalarnej Nordströma (`γ = -1`):**
zarówno kąt ugięcia światła jak i opóźnienie Shapiro znikają tożsamościowo (w odróżnieniu od
`γ = 0`, czyli metryki Soldnera / samego zaburzenia `g₀₀`, dającej `2GM/b`, oraz `γ = 1` OTW `4GM/b`). -/
theorem nordstrom_zero_deflection_and_shapiro (GM b L : ℝ) :
    deflectionIntegral (-1) GM b L = 0 ∧ shapiroIntegral (-1) GM b L = 0 := by
  refine ⟨?_, ?_⟩
  · unfold deflectionIntegral deflectionIntegrand
    have h0 : (fun x : ℝ => (1 + (-1 : ℝ)) * GM * b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3) = fun _ => (0 : ℝ) := by
      funext x; simp
    rw [h0, intervalIntegral.integral_zero]
  · unfold shapiroIntegral shapiroIntegrand
    have h0 : (fun x : ℝ => (1 + (-1 : ℝ)) * GM / Real.sqrt (x ^ 2 + b ^ 2)) = fun _ => (0 : ℝ) := by
      funext x; simp
    rw [h0, intervalIntegral.integral_zero]

/-! ### 3. Całka Lebesgue'a po całej prostej `ℝ` oraz przyosiowe równanie promienia Borna (§5.4c) -/

/-- Całkowalność funkcji podcałkowej kąta ugięcia na całej prostej rzeczywistej `ℝ` dla `0 < b`. -/
theorem deflectionIntegrand_integrable (γ GM : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (deflectionIntegrand γ GM b) volume := by
  have hdom : Integrable (fun x : ℝ => (|(1 + γ) * GM| / b ^ 2) * (1 + (x / b) ^ 2)⁻¹) volume :=
    (integrable_inv_one_add_sq.comp_div hb.ne').const_mul (|(1 + γ) * GM| / b ^ 2)
  have hcont : Continuous (deflectionIntegrand γ GM b) := by
    unfold deflectionIntegrand
    refine Continuous.div continuous_const ?_ fun x =>
      pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
    exact ((continuous_pow 2).add continuous_const).sqrt.pow 3
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hspos : 0 < Real.sqrt (x ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsge : b ≤ Real.sqrt (x ^ 2 + b ^ 2) := by
    have h := Real.sqrt_le_sqrt (show b ^ 2 ≤ x ^ 2 + b ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hb.le] at h
  have hsq : (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 = x ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hcube_ge : b * (x ^ 2 + b ^ 2) ≤ (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 := by
    rw [show (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 = Real.sqrt (x ^ 2 + b ^ 2) * (Real.sqrt (x ^ 2 + b ^ 2)) ^ 2 by ring,
        hsq]
    exact mul_le_mul_of_nonneg_right hsge (by positivity)
  have hden_pos : 0 < b * (x ^ 2 + b ^ 2) := by positivity
  have hdiv_le : b / (Real.sqrt (x ^ 2 + b ^ 2)) ^ 3 ≤ b / (b * (x ^ 2 + b ^ 2)) :=
    div_le_div_of_nonneg_left hb.le hden_pos hcube_ge
  have hrhs : (|(1 + γ) * GM| / b ^ 2) * (1 + (x / b) ^ 2)⁻¹ =
      |(1 + γ) * GM| * (b / (b * (x ^ 2 + b ^ 2))) := by
    have hbne : b ≠ 0 := hb.ne'
    have hxb : x ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [hbne, hxb]
    ring
  rw [hrhs, Real.norm_eq_abs]
  unfold deflectionIntegrand
  rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos (pow_pos hspos 3), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)

/-- **Ścisła całka Lebesgue'a kąta ugięcia po całej prostej `ℝ`:**
`∫ x : ℝ, deflectionIntegrand γ GM b x = 2 * (1 + γ) * GM / b`. -/
theorem deflection_integral_univ (γ GM : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, deflectionIntegrand γ GM b x) = 2 * (1 + γ) * GM / b := by
  have hint := deflectionIntegrand_integrable γ GM hb
  have h1 : Tendsto (fun L : ℝ => ∫ x in (-L)..L, deflectionIntegrand γ GM b x)
      atTop (nhds (∫ x : ℝ, deflectionIntegrand γ GM b x)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun L : ℝ => ∫ x in (-L)..L, deflectionIntegrand γ GM b x)
      atTop (nhds (2 * (1 + γ) * GM / b)) :=
    deflectionIntegral_tendsto γ GM hb
  exact tendsto_nhds_unique h1 h2

/-- **Przyosiowe równanie promienia Borna w słabym polu:**
jeśli nachylenie promienia `y'(x)` spełnia równanie Fermata w pierwszym rzędzie wzdłuż niezaburzonej
prostej `y = b`, czyli `y''(x) = ∂_b n(x, b) = -deflectionIntegrand γ GM b x`, to całkowita zmiana
nachylenia na `[-L, L]` wynosi dokładnie `y' L - y' (-L) = -deflectionIntegral γ GM b L`. -/
theorem paraxial_born_ray_deflection (γ GM : ℝ) {b : ℝ} (hb : 0 < b) (L : ℝ)
    {slope : ℝ → ℝ} (hRay : ∀ x : ℝ, HasDerivAt slope (-deflectionIntegrand γ GM b x) x) :
    slope L - slope (-L) = -deflectionIntegral γ GM b L := by
  have hcont : Continuous (fun x : ℝ => -deflectionIntegrand γ GM b x) := by
    unfold deflectionIntegrand
    refine Continuous.neg (Continuous.div continuous_const ?_ fun x =>
      pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne')
    exact ((continuous_pow 2).add continuous_const).sqrt.pow 3
  have hint : IntervalIntegrable (fun x : ℝ => -deflectionIntegrand γ GM b x) volume (-L) L :=
    hcont.intervalIntegrable (-L) L
  have hftc := integral_eq_sub_of_hasDerivAt (fun x _ => hRay x) hint
  unfold deflectionIntegral
  rw [intervalIntegral.integral_neg] at hftc
  linarith

#print axioms bargmannMonopoleCharge_nonIntWitness
#print axioms exists_bargmannMonopoleCharge_nonInt
#print axioms weakOpticalIndex_eq_tangent
#print axioms opticalIndex_sub_linear_isLittleO
#print axioms nordstrom_zero_deflection_and_shapiro
#print axioms deflectionIntegrand_integrable
#print axioms deflection_integral_univ
#print axioms paraxial_born_ray_deflection

end SeedCore.L5_BargmannCounterexampleAndOpticsLink

import SeedCore.L5_BlochHiggsJackiwRebbi
import SeedCore.L5_Euclidean4DWilsonMC

/-!
# SeedCore.L5_JR3DSymmetriesAnd4DBeta — Dokładna antysymetria chiralno-parzystościowa `jrDiracH` w 3D oraz normalizacja `β` i estymator próbki 4D MC

Fala 15, Moduł 2 — domyka równocześnie dwa kluczowe ogniwa między Lean 4 a numeryką:

1. **Dokładna dyskretna antysymetria 3D operatora `jrDiracH` (wyjaśnienie obserwacji `±E` i `⟨β⟩ = ∓0,98` z `45_RAPORT_JACKIW_REBBI_3D.md` §3):**
   - `chiralParity ι Ψ x i := ((Ψ (ι x) i).1, -(Ψ (ι x) i).2)` (operator `(γ⁵ ⊗ I₂) ∘ 𝒫` w bazie Weyla)
     dla dowolnej inwolucji przestrzennej `ι : Sites n → Sites n` odwracającej kroki (`ι (after a x) = before a (ι x)`).
   - **`jrDiracH_chiralParity_anticomm`**: dla dowolnych parametrów `m r gY : ℝ` (nawet `m ≠ 0`!) oraz tła
     spełniającego `U a (before a (ι x)) = (U a x)ᴴ` i `Φ (ι x) = Φ x` zachodzi ŚCIŚLE:
     `jrDiracH m r gY U Φ (chiralParity ι Ψ) x = - (chiralParity ι (jrDiracH m r gY U Φ Ψ) x)`.
   - **`jrDiracH_eigen_symm`**: dla każdego stanu własnego `H Ψ = E • Ψ` stan `chiralParity ι Ψ`
     jest stanem własnym z przeciwną energią `-E`, o tej samej normie i przeciwnym znaku chiralności
     `jrBetaExp (chiralParity ι Ψ) = - jrBetaExp Ψ`.
2. **Dokładna normalizacja 4D działania Wilsona i estymator próbki Monte Carlo (`50_RAPORT_FALA14` §5.5):**
   - `plaquetteAction4_diag_zero`: dla unitarnych łączy wkład `μ = ν` wynosi `0`.
   - `plaquetteAction4_symm`: `plaquetteAction4 U ν μ x = plaquetteAction4 U μ ν x`.
   - **`wilsonAction4_eq_two_mul_upper`**: formalny dowód, że
     `wilsonAction4 U = 2 * ∑ x, ∑ μ, ∑ ν ∈ Finset.univ.filter (fun ν => μ < ν), plaquetteAction4 U μ ν x`
     (stąd `β_Lean = β_std / (2N) = 1 / g²`: `SU(2)` `β_std = 2,3 ↔ β_Lean = 0,575`, `SU(3)` `β_std = 6,0 ↔ β_Lean = 1,0`).
   - **`sampleAvg_eq_boltzmannAvg_zero`**, **`sampleAvg_wilsonLoop_gauge_invariant`**, **`sampleAvg_wilsonLoop_abs_le`**:
     zwykła średnia arytmetyczna po próbie z Metropolisa / heat-bath równa się `boltzmannAvg 0 cfg O`,
     jest ściśle niezmiennicza cechowo i ograniczona przez wymiar grupy `N`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L5_JR3DSymmetriesAnd4DBeta

open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_Euclidean4DWilsonMC
open Matrix
open scoped BigOperators

/-! ### 1. Dokładna 3D antysymetria chiralno-parzystościowa `(γ⁵ ⊗ I₂) ∘ 𝒫` operatora `jrDiracH` -/

section JR3DSymmetry
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- Operator chiralno-parzystościowy `(γ⁵ ⊗ I₂) ∘ 𝒫` na dublecie 3D:
w bazie Weyla `γ⁵ (ψ_L, ψ_R) = (ψ_L, -ψ_R)`. -/
def chiralParity (ι : Sites n → Sites n) (Ψ : DoubletField n) : DoubletField n :=
  fun x i => ((Ψ (ι x) i).1, -(Ψ (ι x) i).2)

/-- Wartość oczekiwana operatora `β = [[0, I], [I, 0]]` dla dubletu `Ψ`:
`⟨Ψ, β Ψ⟩ = ∑ x, ∑ i, 2 Re ⟨ψ_L, ψ_R⟩`. -/
def jrBetaExp (Ψ : DoubletField n) : ℝ :=
  ∑ x : Sites n, ∑ i : Fin 2, (pairInner (Ψ x i).1 (Ψ x i).2 + pairInner (Ψ x i).2 (Ψ x i).1).re

private lemma isoActPair_neg (M : Mat2) (ψ : Fin 2 → SeedPair) (i : Fin 2) :
    isoActPair M (fun j => -ψ j) i = -isoActPair M ψ i := by
  apply Prod.ext <;>
  · simp only [isoActPair, Prod.fst_neg, Prod.snd_neg, mul_neg, Finset.sum_neg_distrib]

private lemma pauli_neg_aux (a : Fin 3) (u : SeedPair) : pauli a (-u) = -pauli a u := by
  fin_cases a <;>
  · apply Prod.ext <;> simp [pauli, linearStep]

/-- **Dokładna 3D antysymetria chiralno-parzystościowa operatora `jrDiracH`:**
dla dowolnych `m, r, gY : ℝ`, dowolnej inwolucji przestrzennej `ι` spełniającej
`ι (after a x) = before a (ι x)` oraz tła `(U, Φ)` symetrycznego względem `ι`
(`U a (before a (ι x)) = (U a x)ᴴ` oraz `Φ (ι x) = Φ x`) zachodzi ściśle:
`jrDiracH m r gY U Φ (chiralParity ι Ψ) x = - (chiralParity ι (jrDiracH m r gY U Φ Ψ) x)`. -/
theorem jrDiracH_chiralParity_anticomm (m r gY : ℝ)
    (ι : Sites n → Sites n) (hInv : ∀ x, ι (ι x) = x)
    (hStep : ∀ a x, ι (after a x) = before a (ι x))
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (hU : ∀ a x, U a (before a (ι x)) = (U a x)ᴴ)
    (hΦ : ∀ x, Φ (ι x) = Φ x)
    (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    jrDiracH m r gY U Φ (chiralParity ι Ψ) x i =
      -(chiralParity ι (jrDiracH m r gY U Φ Ψ) x i) := by
  have hStepB (a : Fin 3) (y : Sites n) : ι (before a y) = after a (ι y) := by
    have h1 := hStep a (before a y)
    rw [after_before] at h1
    have h2 := congrArg (after a) h1
    rw [after_before] at h2
    exact h2.symm
  have hU_after (a : Fin 3) (y : Sites n) : U a y = (U a (before a (ι y)))ᴴ := by
    rw [hU a y, Matrix.conjTranspose_conjTranspose]
  have hU_before (a : Fin 3) (y : Sites n) : (U a (before a y))ᴴ = U a (ι y) := by
    have h1 := hU a (ι y)
    rw [hInv y] at h1
    rw [h1, Matrix.conjTranspose_conjTranspose]
  have hCov (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
      jrCovDiff U a (fun y => ψ (ι y)) x i = -jrCovDiff U a ψ (ι x) i := by
    unfold jrCovDiff
    beta_reduce
    rw [hStep a x, hStepB a x, hU_after a x, hU_before a x]
    rw [← smul_neg, neg_sub]
  have hCovNeg (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
      jrCovDiff U a (fun y j => -(ψ (ι y) j)) x i = jrCovDiff U a ψ (ι x) i := by
    unfold jrCovDiff
    beta_reduce
    rw [hStep a x, hStepB a x, hU_after a x, hU_before a x]
    rw [isoActPair_neg, isoActPair_neg]
    have hsub : -(isoActPair (U a (before a (ι x)))ᴴ (ψ (before a (ι x))) i) -
        -(isoActPair (U a (ι x)) (ψ (after a (ι x))) i) =
        isoActPair (U a (ι x)) (ψ (after a (ι x))) i -
        isoActPair (U a (before a (ι x)))ᴴ (ψ (before a (ι x))) i := by abel
    rw [hsub]
  have hKinPos (ψ : Sites n → Fin 2 → SeedPair) :
      jrWeylKin 1 U (fun y => ψ (ι y)) x i = -jrWeylKin 1 U ψ (ι x) i := by
    unfold jrWeylKin
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCov a ψ, pauli_neg_aux, smul_neg]
  have hKinNeg (ψ : Sites n → Fin 2 → SeedPair) :
      jrWeylKin (-1) U (fun y j => -(ψ (ι y) j)) x i = jrWeylKin (-1) U ψ (ι x) i := by
    unfold jrWeylKin
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hCovNeg a ψ]
  have hWil (ψ : Sites n → Fin 2 → SeedPair) :
      jrWilsonLap U (fun y => ψ (ι y)) x i = jrWilsonLap U ψ (ι x) i := by
    unfold jrWilsonLap
    refine Finset.sum_congr rfl fun a _ => ?_
    beta_reduce
    rw [hStep a x, hStepB a x, hU_after a x, hU_before a x]
    abel
  have hWilNeg (ψ : Sites n → Fin 2 → SeedPair) :
      jrWilsonLap U (fun y j => -(ψ (ι y) j)) x i = -jrWilsonLap U ψ (ι x) i := by
    unfold jrWilsonLap
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    beta_reduce
    rw [hStep a x, hStepB a x, hU_after a x, hU_before a x, isoActPair_neg, isoActPair_neg, smul_neg]
    abel
  unfold jrDiracH chiralParity
  apply Prod.ext
  · change jrWeylKin 1 U (fun y j => (Ψ (ι y) j).1) x i +
        (m : ℂ) • (-(Ψ (ι x) i).2) +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y j => -(Ψ (ι y) j).2) x i +
        ((-(gY : ℂ) * Complex.I)) • isoActPair (Φ x) (fun j => -(Ψ (ι x) j).2) i =
      -(jrWeylKin 1 U (fun y j => (Ψ y j).1) (ι x) i +
        (m : ℂ) • (Ψ (ι x) i).2 +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y j => (Ψ y j).2) (ι x) i +
        ((-(gY : ℂ) * Complex.I)) • isoActPair (Φ (ι x)) (fun j => (Ψ (ι x) j).2) i)
    rw [hKinPos (fun y j => (Ψ y j).1), hWilNeg (fun y j => (Ψ y j).2), isoActPair_neg, hΦ x,
      smul_neg, smul_neg, smul_neg]
    abel
  · change jrWeylKin (-1) U (fun y j => -(Ψ (ι y) j).2) x i +
        (m : ℂ) • (Ψ (ι x) i).1 +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y j => (Ψ (ι y) j).1) x i +
        (((gY : ℂ) * Complex.I)) • isoActPair (Φ x) (fun j => (Ψ (ι x) j).1) i =
      -(-(jrWeylKin (-1) U (fun y j => (Ψ y j).2) (ι x) i +
        (m : ℂ) • (Ψ (ι x) i).1 +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U (fun y j => (Ψ y j).1) (ι x) i +
        (((gY : ℂ) * Complex.I)) • isoActPair (Φ (ι x)) (fun j => (Ψ (ι x) j).1) i))
    rw [hKinNeg (fun y j => (Ψ y j).2), hWil (fun y j => (Ψ y j).1), hΦ x, neg_neg]

/-- **Symetria widma `±E`, zachowanie normy i odwrócenie znaku `⟨β⟩` dla `jrDiracH`:**
jeśli `H Ψ = E • Ψ`, to `chiralParity ι Ψ` spełnia `H (chiralParity ι Ψ) = (-E) • (chiralParity ι Ψ)`,
ma identyczną normę oraz `jrBetaExp (chiralParity ι Ψ) = - jrBetaExp Ψ`. -/
theorem jrDiracH_eigen_symm (m r gY E : ℝ)
    (ι : Sites n → Sites n) (hInv : ∀ x, ι (ι x) = x)
    (hStep : ∀ a x, ι (after a x) = before a (ι x))
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (hU : ∀ a x, U a (before a (ι x)) = (U a x)ᴴ)
    (hΦ : ∀ x, Φ (ι x) = Φ x)
    (Ψ : DoubletField n)
    (hEig : ∀ x i, jrDiracH m r gY U Φ Ψ x i = (E : ℂ) • Ψ x i) :
    (∀ x i, jrDiracH m r gY U Φ (chiralParity ι Ψ) x i = ((-E : ℝ) : ℂ) • chiralParity ι Ψ x i) ∧
    (∑ x : Sites n, jrDensity (chiralParity ι Ψ x)) = ∑ x : Sites n, jrDensity (Ψ x) ∧
    jrBetaExp (chiralParity ι Ψ) = -jrBetaExp Ψ := by
  let eι : Sites n ≃ Sites n := ⟨ι, ι, hInv, hInv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x i
    rw [jrDiracH_chiralParity_anticomm m r gY ι hInv hStep U Φ hU hΦ Ψ x i]
    unfold chiralParity
    rw [hEig (ι x) i]
    apply Prod.ext <;> simp [neg_smul]
  · have hpt (x : Sites n) : jrDensity (chiralParity ι Ψ x) = jrDensity (Ψ (ι x)) := by
      unfold jrDensity chiralParity diracDensity normSq
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [norm_neg]
    simp_rw [hpt]
    exact Equiv.sum_comp eι (fun y => jrDensity (Ψ y))
  · have hpt (x : Sites n) :
        (∑ i : Fin 2, (pairInner (chiralParity ι Ψ x i).1 (chiralParity ι Ψ x i).2 +
            pairInner (chiralParity ι Ψ x i).2 (chiralParity ι Ψ x i).1).re) =
        -(∑ i : Fin 2, (pairInner (Ψ (ι x) i).1 (Ψ (ι x) i).2 +
            pairInner (Ψ (ι x) i).2 (Ψ (ι x) i).1).re) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold chiralParity
      have h1 : pairInner (Ψ (ι x) i).1 (-(Ψ (ι x) i).2) = -pairInner (Ψ (ι x) i).1 (Ψ (ι x) i).2 := by
        simp [pairInner]
        ring
      have h2 : pairInner (-(Ψ (ι x) i).2) (Ψ (ι x) i).1 = -pairInner (Ψ (ι x) i).2 (Ψ (ι x) i).1 := by
        simp [pairInner]
        ring
      rw [h1, h2, ← neg_add, Complex.neg_re]
    unfold jrBetaExp
    simp_rw [hpt, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp eι (fun y => ∑ i : Fin 2, (pairInner (Ψ y i).1 (Ψ y i).2 +
      pairInner (Ψ y i).2 (Ψ y i).1).re)

end JR3DSymmetry

/-! ### 2. Normalizacja 4D działania Wilsona (`β_Lean = β_std / (2N)`) i estymator próbki MC -/

section Wilson4DBetaAndSample
variable {n : Fin 4 → ℕ} [∀ μ, NeZero (n μ)]

/-- Przekątniowe plakietki `μ = ν` dają zerowy wkład do `wilsonAction4` dla pól unitarnych. -/
theorem plaquetteAction4_diag_zero {N : ℕ} {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) (μ : Fin 4) (x : Sites4 n) :
    plaquetteAction4 U μ μ x = 0 := by
  have hloop : wilsonLoop4 U μ μ 1 1 x = 1 := by
    unfold wilsonLoop4
    simp only [transport4_one, shift4_one]
    have h1 := (hU μ (after4 μ x)).2
    have h2 := (hU μ x).2
    calc U μ x * U μ (after4 μ x) * (U μ (after4 μ x))ᴴ * (U μ x)ᴴ
        = U μ x * (U μ (after4 μ x) * (U μ (after4 μ x))ᴴ) * (U μ x)ᴴ := by simp only [Matrix.mul_assoc]
      _ = U μ x * (U μ x)ᴴ := by rw [h1, Matrix.mul_one]
      _ = 1 := h2
  unfold plaquetteAction4 wilsonLoopObs4
  rw [hloop, Matrix.trace_one]
  simp

/-- Symetria plakietki względem zamiany osi `(μ, ν) ↔ (ν, μ)` (sprzężenie hermitowskie pętli). -/
theorem plaquetteAction4_symm {N : ℕ} (U : Links4 n N) (μ ν : Fin 4) (x : Sites4 n) :
    plaquetteAction4 U ν μ x = plaquetteAction4 U μ ν x := by
  have hdag : wilsonLoop4 U ν μ 1 1 x = (wilsonLoop4 U μ ν 1 1 x)ᴴ := by
    unfold wilsonLoop4
    simp only [transport4_one, shift4_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have htr (M : Matrix (Fin N) (Fin N) ℂ) : (Matrix.trace Mᴴ).re = (Matrix.trace M).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.conj_re]
  unfold plaquetteAction4 wilsonLoopObs4
  rw [hdag, htr]

/-- **Dokładna normalizacja 4D działania Wilsona (`β_Lean = β_std / (2N) = 1/g²`):**
ponieważ `wilsonAction4` sumuje po wszystkich parach `(μ, ν)` (w tym `μ = ν` z wkładem 0 oraz obie
orientacje `μ < ν` i `ν < μ`), równa się ono DOKŁADNIE dwukrotności sumy po parach nieuporządkowanych `μ < ν`. -/
theorem wilsonAction4_eq_two_mul_upper {N : ℕ} {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) :
    wilsonAction4 U =
      2 * ∑ x : Sites4 n, ∑ μ : Fin 4,
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaquetteAction4 U μ ν x := by
  unfold wilsonAction4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd : ∀ μ : Fin 4, plaquetteAction4 U μ μ x = 0 := fun μ => plaquetteAction4_diag_zero hU μ x
  have hs : ∀ μ ν : Fin 4, plaquetteAction4 U ν μ x = plaquetteAction4 U μ ν x :=
    fun μ ν => plaquetteAction4_symm U μ ν x
  have hlt (a b : Fin 4) : (a < b) ↔ a.val < b.val := Iff.rfl
  simp only [Fin.sum_univ_four, Finset.sum_filter, hlt]
  norm_num
  simp only [hd, hs]
  ring

/-- Zwykła średnia arytmetyczna po próbie `M` konfiguracji z Metropolisa / heat-bath
(już wylosowanych z rozkładu Boltzmanna `∝ exp(-β S_W[U])` — bez podwójnego ważenia!). -/
def sampleAvg {N M : ℕ} (cfg : Fin M → Links4 n N) (O : Links4 n N → ℝ) : ℝ :=
  (∑ i : Fin M, O (cfg i)) / (M : ℝ)

/-- **Zwykła średnia po próbie MC to dokładnie `boltzmannAvg` dla `β = 0`.** -/
theorem sampleAvg_eq_boltzmannAvg_zero {N M : ℕ} (cfg : Fin M → Links4 n N) (O : Links4 n N → ℝ) :
    sampleAvg cfg O = boltzmannAvg 0 cfg O := by
  unfold sampleAvg boltzmannAvg partitionSum boltzmannWeight
  simp

/-- Niezmienniczość cechowania zwykłej średniej próbkowej 4D pętli Wilsona. -/
theorem sampleAvg_wilsonLoop_gauge_invariant {N M : ℕ}
    (cfg : Fin M → Links4 n N) (G : Fin M → Gauge4 n N)
    (hG : ∀ i y, IsUnitaryMat (G i y)) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    sampleAvg (fun i => gaugeTransform4 (G i) (cfg i)) (fun U => wilsonLoopObs4 U μ ν R T x) =
      sampleAvg cfg (fun U => wilsonLoopObs4 U μ ν R T x) := by
  rw [sampleAvg_eq_boltzmannAvg_zero, sampleAvg_eq_boltzmannAvg_zero]
  exact boltzmannAvg_wilsonLoop_gauge_invariant 0 cfg G hG μ ν R T x

/-- Ograniczenie zwykłej średniej próbkowej 4D pętli Wilsona: `|sampleAvg W| ≤ N`. -/
theorem sampleAvg_wilsonLoop_abs_le {N M : ℕ} (hM : 0 < M)
    (cfg : Fin M → Links4 n N) (hU : ∀ i ρ y, IsUnitaryMat (cfg i ρ y))
    (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    |sampleAvg cfg (fun U => wilsonLoopObs4 U μ ν R T x)| ≤ (N : ℝ) := by
  rw [sampleAvg_eq_boltzmannAvg_zero]
  exact boltzmannAvg_wilsonLoop_abs_le hM 0 cfg hU μ ν R T x

end Wilson4DBetaAndSample

#print axioms jrDiracH_chiralParity_anticomm
#print axioms jrDiracH_eigen_symm
#print axioms plaquetteAction4_diag_zero
#print axioms plaquetteAction4_symm
#print axioms wilsonAction4_eq_two_mul_upper
#print axioms sampleAvg_eq_boltzmannAvg_zero
#print axioms sampleAvg_wilsonLoop_gauge_invariant
#print axioms sampleAvg_wilsonLoop_abs_le

end SeedCore.L5_JR3DSymmetriesAnd4DBeta

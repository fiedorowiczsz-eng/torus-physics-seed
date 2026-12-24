import SeedCore.L5_WilsonLoopsAndConfinementBase

/-!
# SeedCore.L5_Euclidean4DWilsonMC — Euklidesowa 4D krata cechowania `U(N)`/`SU(2)`/`SU(3)`, pętle czasoprzestrzenne `W(R, T)`, działanie Wilsona i średnia Boltzmanna `⟨W⟩`

Fala 14, Moduł 2 — zamyka wprost punkty audytowe §5.5, §5.6 i §5.7 z `47_RAPORT_FALA13_BRIDGE_WILSON.txt`,
tworząc bazę **1-do-1 pod 4D Monte Carlo (Etap 3B)** na dowolnym 4-torusie euklidesowym `Sites4 n`:

1. **Geometria 4-torusa euklidesowego `Sites4 n` (`n : Fin 4 → ℕ`, osie przestrzenne + czas euklidesowy):**
   - `after4`, `after4_comm`, `shift4`, `shift4_comm`.
2. **Prostokątne 4D pętle Wilsona `wilsonLoop4 U μ ν R T x` (w tym czasoprzestrzenne `(i, 3)`):**
   - `transport4_unitary`, `transport4_gauge_covariant`,
   - `wilsonLoop4_unitary`, `wilsonLoop4_gauge_covariant`,
   - **`wilsonLoopObs4_gauge_invariant`**: ścisła niezmienniczość `Re Tr W_{μν}(R, T, x)` pod lokalnym `U(N)`,
   - **`wilsonLoopObs4_abs_le`**: `|Re Tr W_{μν}(R, T, x)| ≤ N`.
3. **Pełne 4D euklidesowe działanie Wilsona `wilsonAction4 U`:**
   - `plaquetteAction4 U μ ν x := (N : ℝ) - wilsonLoopObs4 U μ ν 1 1 x` (dla `SU(2)`: `2(1 - ½ Re Tr P)`, dla `SU(3)`: `3(1 - ⅓ Re Tr P)`).
   - **`wilsonAction4_nonneg`**: `0 ≤ wilsonAction4 U` dla każdego pola unitarnego.
   - **`wilsonAction4_gauge_invariant`**: ścisła niezmienniczość `wilsonAction4 (gaugeTransform4 G U) = wilsonAction4 U`.
4. **Kwantowa/statystyczna średnia Boltzmanna na skończonym zespole konfiguracji (`boltzmannAvg`, baza Monte Carlo):**
   - `boltzmannWeight β U := Real.exp (-β * wilsonAction4 U)`, `partitionSum β cfg`, `boltzmannAvg β cfg O`.
   - **`partitionSum_pos`**: `0 < partitionSum β cfg` dla `0 < M`.
   - **`boltzmannAvg_wilsonLoop_gauge_invariant`**: niezależna transformacja cechowania `G i` dla każdej konfiguracji `cfg i` pozostawia średnią `⟨Re Tr W_{μν}(R, T, x)⟩_β` ściśle niezmienniczą.
   - **`boltzmannAvg_wilsonLoop_abs_le`**: `|⟨Re Tr W_{μν}(R, T, x)⟩_β| ≤ N`.
5. **Bezpieczna dziedzina dodatniości ilorazu Creutza (`creutzRatio_pos_arg_pos`, §5.7):**
   - Jawne potwierdzenie, że dla dodatnich średnich `W(R,T) > 0` argument logarytmu jest ściśle dodatni,
     a dla prawa powierzchniowo-obwodowego iloraz izoluje napięcie struny `σ`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace SeedCore.L5_Euclidean4DWilsonMC

open SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_WilsonLoopsAndConfinementBase
open Matrix
open scoped BigOperators

section Torus4D
variable {n : Fin 4 → ℕ} [∀ μ, NeZero (n μ)]

/-! ### 1. Okresowy 4-torus euklidesowy `Sites4 n` i przesunięcia wzdłuż 4 osi -/

/-- Węzły 4-wymiarowego torusa euklidesowego `∏_{μ : Fin 4} Fin (n μ)`. -/
abbrev Sites4 (n : Fin 4 → ℕ) : Type := ∀ μ : Fin 4, Fin (n μ)

/-- Przesunięcie o jeden krok wzdłuż osi `μ : Fin 4` (modulo `n μ`). -/
def after4 (μ : Fin 4) (x : Sites4 n) : Sites4 n :=
  Function.update x μ ⟨((x μ).val + 1) % n μ, Nat.mod_lt _ (NeZero.pos (n μ))⟩

theorem after4_comm (μ ν : Fin 4) (x : Sites4 n) :
    after4 μ (after4 ν x) = after4 ν (after4 μ x) := by
  by_cases h : μ = ν
  · subst h; rfl
  · funext ρ
    unfold after4
    by_cases h1 : ρ = μ
    · subst h1
      have hne : ρ ≠ ν := h
      simp [Function.update, hne]
    · by_cases h2 : ρ = ν
      · subst h2
        have hne : ρ ≠ μ := Ne.symm h
        simp [Function.update, hne]
      · simp [Function.update, h1, h2]

/-- Przesunięcie o `k : ℕ` kroków wzdłuż osi `μ : Fin 4`. -/
def shift4 (μ : Fin 4) : ℕ → Sites4 n → Sites4 n
  | 0, x => x
  | k + 1, x => after4 μ (shift4 μ k x)

theorem shift4_zero (μ : Fin 4) (x : Sites4 n) : shift4 μ 0 x = x := rfl
theorem shift4_one (μ : Fin 4) (x : Sites4 n) : shift4 μ 1 x = after4 μ x := rfl
theorem shift4_succ (μ : Fin 4) (k : ℕ) (x : Sites4 n) :
    shift4 μ (k + 1) x = after4 μ (shift4 μ k x) := rfl

theorem shift4_after4_comm (μ ν : Fin 4) (k : ℕ) (x : Sites4 n) :
    shift4 μ k (after4 ν x) = after4 ν (shift4 μ k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shift4_succ, ih, after4_comm]

theorem shift4_comm (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    shift4 μ R (shift4 ν T x) = shift4 ν T (shift4 μ R x) := by
  induction R with
  | zero => rfl
  | succ R ih => simp only [shift4_succ, ih, shift4_after4_comm]

/-! ### 2. 4D pola łączy `U(N)`, lokalne cechowanie i prostokątne pętle czasoprzestrzenne `W(R, T)` -/

abbrev Links4 (n : Fin 4 → ℕ) (N : ℕ) : Type := Fin 4 → Sites4 n → Matrix (Fin N) (Fin N) ℂ
abbrev Gauge4 (n : Fin 4 → ℕ) (N : ℕ) : Type := Sites4 n → Matrix (Fin N) (Fin N) ℂ

/-- Lokalna transformacja cechowania `U(N)` na 4-torusie: `U'_μ(x) = G(x) U_μ(x) G(x+μ)ᴴ`. -/
def gaugeTransform4 {N : ℕ} (G : Gauge4 n N) (U : Links4 n N) : Links4 n N :=
  fun μ x => G x * U μ x * (G (after4 μ x))ᴴ

/-- Transport równoległy `k` kolejnych łączy wzdłuż osi `μ : Fin 4`. -/
def transport4 {N : ℕ} (U : Links4 n N) (μ : Fin 4) :
    ℕ → Sites4 n → Matrix (Fin N) (Fin N) ℂ
  | 0, _ => 1
  | k + 1, x => transport4 U μ k x * U μ (shift4 μ k x)

theorem transport4_one {N : ℕ} (U : Links4 n N) (μ : Fin 4) (x : Sites4 n) :
    transport4 U μ 1 x = U μ x := by
  simp [transport4, shift4]

theorem transport4_unitary {N : ℕ} {U : Links4 n N}
    (hU : ∀ ν y, IsUnitaryMat (U ν y)) (μ : Fin 4) (k : ℕ) (x : Sites4 n) :
    IsUnitaryMat (transport4 U μ k x) := by
  induction k with
  | zero => exact isUnitaryMat_one N
  | succ k ih => exact isUnitaryMat_mul ih (hU μ (shift4 μ k x))

theorem transport4_gauge_covariant {N : ℕ} (G : Gauge4 n N)
    (hG : ∀ y, IsUnitaryMat (G y)) (U : Links4 n N) (μ : Fin 4) (k : ℕ) (x : Sites4 n) :
    transport4 (gaugeTransform4 G U) μ k x =
      G x * transport4 U μ k x * (G (shift4 μ k x))ᴴ := by
  induction k with
  | zero =>
    simp only [transport4, shift4, Matrix.mul_one, (hG x).2]
  | succ k ih =>
    simp only [transport4, shift4_succ, ih, gaugeTransform4]
    have hc : ∀ (y : Sites4 n) (M : Matrix (Fin N) (Fin N) ℂ), (G y)ᴴ * (G y * M) = M :=
      fun y M => by rw [← Matrix.mul_assoc, (hG y).1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hc]

/-- 4D prostokątna pętla Wilsona `W_{μν}(R, T, x)` (dla `μ ∈ {0,1,2}`, `ν = 3`: pętla czasoprzestrzenna `R × T`). -/
def wilsonLoop4 {N : ℕ} (U : Links4 n N) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    Matrix (Fin N) (Fin N) ℂ :=
  transport4 U μ R x *
  transport4 U ν T (shift4 μ R x) *
  (transport4 U μ R (shift4 ν T x))ᴴ *
  (transport4 U ν T x)ᴴ

theorem wilsonLoop4_unitary {N : ℕ} {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    IsUnitaryMat (wilsonLoop4 U μ ν R T x) :=
  isUnitaryMat_mul
    (isUnitaryMat_mul
      (isUnitaryMat_mul (transport4_unitary hU μ R x) (transport4_unitary hU ν T (shift4 μ R x)))
      (isUnitaryMat_conjTranspose (transport4_unitary hU μ R (shift4 ν T x))))
    (isUnitaryMat_conjTranspose (transport4_unitary hU ν T x))

theorem wilsonLoop4_gauge_covariant {N : ℕ} (G : Gauge4 n N)
    (hG : ∀ y, IsUnitaryMat (G y)) (U : Links4 n N) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    wilsonLoop4 (gaugeTransform4 G U) μ ν R T x =
      G x * wilsonLoop4 U μ ν R T x * (G x)ᴴ := by
  unfold wilsonLoop4
  rw [transport4_gauge_covariant G hG U μ R x,
      transport4_gauge_covariant G hG U ν T (shift4 μ R x),
      transport4_gauge_covariant G hG U μ R (shift4 ν T x),
      transport4_gauge_covariant G hG U ν T x]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [shift4_comm μ ν R T x]
  have hc : ∀ (y : Sites4 n) (M : Matrix (Fin N) (Fin N) ℂ), (G y)ᴴ * (G y * M) = M :=
    fun y M => by rw [← Matrix.mul_assoc, (hG y).1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hc]

/-- Obserwabla 4D pętli Wilsona `Re Tr W_{μν}(R, T, x)`. -/
def wilsonLoopObs4 {N : ℕ} (U : Links4 n N) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) : ℝ :=
  (Matrix.trace (wilsonLoop4 U μ ν R T x)).re

theorem wilsonLoopObs4_gauge_invariant {N : ℕ} (G : Gauge4 n N)
    (hG : ∀ y, IsUnitaryMat (G y)) (U : Links4 n N) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    wilsonLoopObs4 (gaugeTransform4 G U) μ ν R T x = wilsonLoopObs4 U μ ν R T x := by
  unfold wilsonLoopObs4
  rw [wilsonLoop4_gauge_covariant G hG U μ ν R T x, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, (hG x).1, Matrix.one_mul]

theorem wilsonLoopObs4_abs_le {N : ℕ} {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    |wilsonLoopObs4 U μ ν R T x| ≤ (N : ℝ) :=
  unitary_trace_re_abs_le (wilsonLoop4_unitary hU μ ν R T x)

/-! ### 3. Pełne 4D euklidesowe działanie Wilsona `wilsonAction4 U` -/

/-- Wkład pojedynczej 4D plakietki `(μ, ν)` w węźle `x`: `N - Re Tr(W_{μν}(1, 1, x)) ≥ 0`. -/
def plaquetteAction4 {N : ℕ} (U : Links4 n N) (μ ν : Fin 4) (x : Sites4 n) : ℝ :=
  (N : ℝ) - wilsonLoopObs4 U μ ν 1 1 x

/-- Pełne 4D euklidesowe działanie Wilsona na torusie `Sites4 n`. -/
def wilsonAction4 {N : ℕ} (U : Links4 n N) : ℝ :=
  ∑ x : Sites4 n, ∑ μ : Fin 4, ∑ ν : Fin 4, plaquetteAction4 U μ ν x

theorem plaquetteAction4_nonneg {N : ℕ} {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) (μ ν : Fin 4) (x : Sites4 n) :
    0 ≤ plaquetteAction4 U μ ν x := by
  unfold plaquetteAction4
  have h := (abs_le.mp (wilsonLoopObs4_abs_le hU μ ν 1 1 x)).2
  linarith

theorem wilsonAction4_nonneg {N : ℕ} {U : Links4 n N}
    (hU : ∀ ρ y, IsUnitaryMat (U ρ y)) :
    0 ≤ wilsonAction4 U :=
  Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => plaquetteAction4_nonneg hU _ _ _

/-- **Ścisła lokalna niezmienniczość cechowania pełnego 4D euklidesowego działania Wilsona.** -/
theorem wilsonAction4_gauge_invariant {N : ℕ} (G : Gauge4 n N)
    (hG : ∀ y, IsUnitaryMat (G y)) (U : Links4 n N) :
    wilsonAction4 (gaugeTransform4 G U) = wilsonAction4 U := by
  unfold wilsonAction4 plaquetteAction4
  refine Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
  rw [wilsonLoopObs4_gauge_invariant G hG U μ ν 1 1 x]

/-! ### 4. Kwantowa/statystyczna średnia Boltzmanna `⟨W(R, T)⟩_β` na zespole 4D konfiguracji -/

/-- Waga Boltzmanna konfiguracji `U` przy odwrotnym sprzężeniu `β`: `exp(-β · S_W[U]) > 0`. -/
def boltzmannWeight {N : ℕ} (β : ℝ) (U : Links4 n N) : ℝ :=
  Real.exp (-β * wilsonAction4 U)

/-- Funkcja podziału `Z_β` na skończonym zespole `M` konfiguracji 4D. -/
def partitionSum {N M : ℕ} (β : ℝ) (cfg : Fin M → Links4 n N) : ℝ :=
  ∑ i : Fin M, boltzmannWeight β (cfg i)

/-- Ważona średnia Boltzmanna obserwabli `O` na zespole 4D konfiguracji: `⟨O⟩_β`. -/
def boltzmannAvg {N M : ℕ} (β : ℝ) (cfg : Fin M → Links4 n N) (O : Links4 n N → ℝ) : ℝ :=
  (∑ i : Fin M, boltzmannWeight β (cfg i) * O (cfg i)) / partitionSum β cfg

theorem partitionSum_pos {N M : ℕ} (hM : 0 < M) (β : ℝ) (cfg : Fin M → Links4 n N) :
    0 < partitionSum β cfg := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  unfold partitionSum boltzmannWeight
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- **Ścisła niezmienniczość cechowania średniej Boltzmanna `⟨Re Tr W_{μν}(R, T, x)⟩_β`:**
każda konfiguracja `cfg i` w zespole może zostać poddana niezależnej lokalnej transformacji
cechowania `G i : Gauge4 n N` bez zmiany wartości oczekiwanej pętli Wilsona. -/
theorem boltzmannAvg_wilsonLoop_gauge_invariant {N M : ℕ} (β : ℝ)
    (cfg : Fin M → Links4 n N) (G : Fin M → Gauge4 n N)
    (hG : ∀ i y, IsUnitaryMat (G i y)) (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    boltzmannAvg β (fun i => gaugeTransform4 (G i) (cfg i))
        (fun U => wilsonLoopObs4 U μ ν R T x) =
      boltzmannAvg β cfg (fun U => wilsonLoopObs4 U μ ν R T x) := by
  unfold boltzmannAvg partitionSum boltzmannWeight
  have hS : ∀ i, wilsonAction4 (gaugeTransform4 (G i) (cfg i)) = wilsonAction4 (cfg i) :=
    fun i => wilsonAction4_gauge_invariant (G i) (hG i) (cfg i)
  have hW : ∀ i, wilsonLoopObs4 (gaugeTransform4 (G i) (cfg i)) μ ν R T x =
      wilsonLoopObs4 (cfg i) μ ν R T x :=
    fun i => wilsonLoopObs4_gauge_invariant (G i) (hG i) (cfg i) μ ν R T x
  simp only [hS, hW]

/-- **Ograniczoność średniej Boltzmanna 4D pętli Wilsona:**
dla dowolnego zespołu unitarnych konfiguracji 4D (`M > 0`) zachodzi `|⟨Re Tr W_{μν}(R, T, x)⟩_β| ≤ N`. -/
theorem boltzmannAvg_wilsonLoop_abs_le {N M : ℕ} (hM : 0 < M) (β : ℝ)
    (cfg : Fin M → Links4 n N) (hU : ∀ i ρ y, IsUnitaryMat (cfg i ρ y))
    (μ ν : Fin 4) (R T : ℕ) (x : Sites4 n) :
    |boltzmannAvg β cfg (fun U => wilsonLoopObs4 U μ ν R T x)| ≤ (N : ℝ) := by
  have hZ : 0 < partitionSum β cfg := partitionSum_pos hM β cfg
  unfold boltzmannAvg
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  calc |∑ i : Fin M, boltzmannWeight β (cfg i) * wilsonLoopObs4 (cfg i) μ ν R T x|
      ≤ ∑ i : Fin M, |boltzmannWeight β (cfg i) * wilsonLoopObs4 (cfg i) μ ν R T x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin M, boltzmannWeight β (cfg i) * |wilsonLoopObs4 (cfg i) μ ν R T x| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_pos (show 0 < boltzmannWeight β (cfg i) from Real.exp_pos _)]
    _ ≤ ∑ i : Fin M, boltzmannWeight β (cfg i) * (N : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left
          (wilsonLoopObs4_abs_le (hU i) μ ν R T x) (Real.exp_pos _).le
    _ = (N : ℝ) * partitionSum β cfg := by
        unfold partitionSum
        rw [← Finset.sum_mul, mul_comm]

end Torus4D

/-! ### 5. Bezpieczna dziedzina dodatniości ilorazu Creutza (§5.7) -/

/-- Warunek dodatniości wszystkich 4 średnich pętli w ilorazie Creutza (chroniący przed `Real.log |x|` na szumie MC). -/
def CreutzPosArgs (W : ℕ → ℕ → ℝ) (R T : ℕ) : Prop :=
  0 < W (R + 1) (T + 1) ∧ 0 < W R T ∧ 0 < W (R + 1) T ∧ 0 < W R (T + 1)

theorem creutzRatio_pos_arg_pos {W : ℕ → ℕ → ℝ} {R T : ℕ} (h : CreutzPosArgs W R T) :
    0 < (W (R + 1) (T + 1) * W R T) / (W (R + 1) T * W R (T + 1)) := by
  exact div_pos (mul_pos h.1 h.2.1) (mul_pos h.2.2.1 h.2.2.2)

theorem creutzRatio_area_perimeter_pos {C σ μ : ℝ} (hC : 0 < C) (R T : ℕ) :
    CreutzPosArgs (fun r t => C * Real.exp (-(σ * (r : ℝ) * (t : ℝ) + μ * ((r : ℝ) + (t : ℝ))))) R T ∧
    creutzRatio (fun r t => C * Real.exp (-(σ * (r : ℝ) * (t : ℝ) + μ * ((r : ℝ) + (t : ℝ))))) R T = σ :=
  ⟨⟨mul_pos hC (Real.exp_pos _), mul_pos hC (Real.exp_pos _),
    mul_pos hC (Real.exp_pos _), mul_pos hC (Real.exp_pos _)⟩,
   creutzRatio_area_perimeter_exact hC R T⟩

#print axioms after4_comm
#print axioms shift4_comm
#print axioms transport4_unitary
#print axioms transport4_gauge_covariant
#print axioms wilsonLoop4_unitary
#print axioms wilsonLoop4_gauge_covariant
#print axioms wilsonLoopObs4_gauge_invariant
#print axioms wilsonLoopObs4_abs_le
#print axioms wilsonAction4_nonneg
#print axioms wilsonAction4_gauge_invariant
#print axioms partitionSum_pos
#print axioms boltzmannAvg_wilsonLoop_gauge_invariant
#print axioms boltzmannAvg_wilsonLoop_abs_le
#print axioms creutzRatio_pos_arg_pos
#print axioms creutzRatio_area_perimeter_pos

end SeedCore.L5_Euclidean4DWilsonMC

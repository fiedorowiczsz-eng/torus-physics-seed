import SeedCore.L0_SpinorLorentz
import SeedCore.L3_LatticeNonAbelian
import SeedCore.L4_DiracWilsonMaxwell
import SeedCore.L5_SpinMagneticAndNoether

/-!
# SeedCore.L5_BlochHiggsJackiwRebbi — Wektor Blocha Ziarna jako pole Higgsa, włókno Hopfa i 3D dublet Jackiwa–Rebbiego `SU(2)`

Fala 11, Moduł 2 (Blok 1 planu ataku) — formalizuje w Lean 4 dokładnie tę strukturę,
która połączyła Ziarno `L0`, bezmasowy foton monopola Georgi–Glashowa (`gg.py`) oraz
3D mod związany Jackiwa–Rebbiego z warstwy Diraca–Wilsona `L4`:

1. **Pole Higgsa z wektora Blocha Ziarna (`blochHiggs u := hermOf (seedVec u) - (normSq u) • I₂`):**
   - `blochHiggs_hermitian` i `blochHiggs_traceless`: `blochHiggs u ∈ su(2)` (bezśladowa hermitowska).
   - `blochHiggs_sq`: `(blochHiggs u)² = (normSq u)² • I₂`.
   - `blochHiggs_eigen_seed`: `blochHiggs u` działa na samo Ziarno `u` z wartością własną `+normSq u`.
   - `blochHiggs_hopf_phase_invariant`: mnożenie przez fazę `u ↦ rot γ • u` nie zmienia `blochHiggs u`.
   - `blochHiggs_su2_adjoint_covariant`: dla `U ∈ SU(2)` zachodzi dokładnie
     `blochHiggs (spinorAct U u) = U * blochHiggs u * Uᴴ` (reprezentacja dołączona Georgi–Glashowa).
2. **Nieprzełamane `U(1)` = włókno Hopfa (formalny dowód braku masy Meissnera fotonu):**
   - `hopfRot γ u := cos γ • I₂ + (i sin γ / normSq u) • blochHiggs u`.
   - **`hopfRot_acts_as_phase`**: dla `normSq u ≠ 0`, `spinorAct (hopfRot γ u) u = rot γ • u`.
   - **`hopfRot_stabilizes_blochHiggs`**: `hopfRot γ u * blochHiggs u * (hopfRot γ u)ᴴ = blochHiggs u`
     (kondensat wektora Blocha jest ściśle niezmienniczy pod obrotem wokół własnej osi — w przeciwieństwie
     do naładowanego kondensatu M12 nie generuje przerwy Meissnera fotonu!).
3. **3D dublet Diraca–Wilsona `SU(2)` ze sprzężeniem chiralnym Yukawy do pola Higgsa `Φ` (`jrDiracH`):**
   - Dokładnie operator przetestowany w `atak_wezly_1_4.py` (gdzie człon Wilsona `r > 0` usuwa
     7 podwajaczy i zostawia jedyny stan związany Jackiwa–Rebbiego z `⟨S·T⟩ → -3/4`).
   - `jrDiracH_hermitian`: ścisła hermitowskość na dowolnym 3-torusie `Sites n` dla każdego `U`
     i każdego hermitowskiego `Φ`.
   - `jrDiracH_su2_gauge_covariant`: pełna lokalna kowariancja cechowania `SU(2)`
     (`U ↦ G U Gᴴ`, `Φ ↦ G Φ Gᴴ`, `Ψ ↦ G Ψ`).
   - `jr_norm_conserved`: zachowanie całkowitej normy fermionowej w czasie.

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace SeedCore.L5_BlochHiggsJackiwRebbi

open SeedCore L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open Matrix
open scoped BigOperators

/-! ### 1. Wektor Blocha Ziarna jako pole Higgsa w reprezentacji dołączonej `SU(2)` i włókno Hopfa -/

/-- Macierz Higgsa w `su(2)` wygenerowana z pary Ziarna `u ∈ ℂ²`:
`blochHiggs u = X(p(u)) - ‖u‖² I₂ = 2 u u† - ‖u‖² I₂`. -/
def blochHiggs (u : SeedPair) : Mat2 :=
  hermOf (seedVec u) - (normSq u : ℂ) • (1 : Mat2)

theorem blochHiggs_explicit (u : SeedPair) :
    blochHiggs u =
      !![(u.1 * star u.1 - u.2 * star u.2), 2 * (u.1 * star u.2);
         2 * (u.2 * star u.1), (u.2 * star u.2 - u.1 * star u.1)] := by
  unfold blochHiggs
  rw [hermOf_seedVec]
  have hn : (normSq u : ℂ) = u.1 * star u.1 + u.2 * star u.2 := by
    rw [← pairInner_self]
    unfold pairInner
    ring
  rw [hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem blochHiggs_hermitian (u : SeedPair) : (blochHiggs u)ᴴ = blochHiggs u := by
  rw [blochHiggs_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring

theorem blochHiggs_traceless (u : SeedPair) : Matrix.trace (blochHiggs u) = 0 := by
  rw [blochHiggs_explicit, Matrix.trace_fin_two]
  simp

theorem blochHiggs_sq (u : SeedPair) :
    blochHiggs u * blochHiggs u = ((normSq u : ℂ) ^ 2) • (1 : Mat2) := by
  rw [blochHiggs_explicit]
  have hn : (normSq u : ℂ) = u.1 * star u.1 + u.2 * star u.2 := by
    rw [← pairInner_self]
    unfold pairInner
    ring
  rw [hn]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem blochHiggs_eigen_seed (u : SeedPair) :
    spinorAct (blochHiggs u) u = (normSq u : ℂ) • u := by
  rw [blochHiggs_explicit]
  have hn : (normSq u : ℂ) = u.1 * star u.1 + u.2 * star u.2 := by
    rw [← pairInner_self]
    unfold pairInner
    ring
  rw [hn]
  apply Prod.ext <;> simp [spinorAct, linearStep] <;> ring

/-- **Niezmienniczość pod wspólną fazą (włókno Hopfa):** `u ↦ rot γ • u` nie zmienia `blochHiggs u`. -/
theorem blochHiggs_hopf_phase_invariant (γ : ℝ) (u : SeedPair) :
    blochHiggs (rot γ • u) = blochHiggs u := by
  rw [blochHiggs_explicit, blochHiggs_explicit]
  have hunit : rot γ * star (rot γ) = 1 := by
    rw [mul_comm, rot_star_mul_self]
  have key (a b : ℂ) : rot γ * a * star (rot γ * b) = a * star b := by
    rw [star_mul']
    linear_combination (a * star b) * hunit
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, key]

/-- **Kowariancja w reprezentacji dołączonej `SU(2)`:**
dla dowolnego `U ∈ SU(2)` zachodzi `blochHiggs (U u) = U * blochHiggs u * Uᴴ`. -/
theorem blochHiggs_su2_adjoint_covariant {U : Mat2} (hU : IsSU2Mat U) (u : SeedPair) :
    blochHiggs (spinorAct U u) = U * blochHiggs u * Uᴴ := by
  have hNorm : normSq (spinorAct U u) = normSq u := by
    have h0 := congrFun (seedVec_spinorAct U u) 0
    have hU00 : lorentz U 0 0 = 1 := by
      rw [lorentz_zero_zero_trace, hU.2.1, Matrix.trace_one]; norm_num
    have hU0k (b : Fin 3) : lorentz U 0 b.succ = 0 := by
      rw [lorentz, Matrix.of_apply, tau_zero, Matrix.one_mul, Matrix.trace_mul_comm,
          ← Matrix.mul_assoc, hU.1, Matrix.one_mul]
      fin_cases b <;> simp [tau, Matrix.trace_fin_two]
    rw [seedVec_zero] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
    have h1 := hU0k 0; have h2 := hU0k 1; have h3 := hU0k 2
    change lorentz U 0 1 = 0 at h1
    change lorentz U 0 2 = 0 at h2
    change lorentz U 0 3 = 0 at h3
    rw [hU00, h1, h2, h3, seedVec_zero] at h0
    linarith
  unfold blochHiggs
  rw [hermOf_seedVec_spinorAct, hNorm, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU.2.1]

/-- Obrót w `SU(2)` wokół lokalnej osi Blocha `n = blochHiggs u / ‖u‖²`:
`hopfRot γ u = cos γ · I₂ + (i sin γ / ‖u‖²) · blochHiggs u`. -/
def hopfRot (γ : ℝ) (u : SeedPair) : Mat2 :=
  (Real.cos γ : ℂ) • (1 : Mat2) + (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) • blochHiggs u

theorem hopfRot_unitary (γ : ℝ) {u : SeedPair} (hu : normSq u ≠ 0) :
    IsUnitaryMat (hopfRot γ u) := by
  have hne : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hdag : (hopfRot γ u)ᴴ =
      (Real.cos γ : ℂ) • (1 : Mat2) - (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) • blochHiggs u := by
    unfold hopfRot
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, blochHiggs_hermitian]
    have h1 : star (Real.cos γ : ℂ) = (Real.cos γ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have h2 : star (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) =
        -(((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) := by
      rw [Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    rw [h1, h2, neg_smul, sub_eq_add_neg]
  have hcs : ((Real.cos γ : ℂ) ^ 2) + ((Real.sin γ : ℂ) ^ 2) = 1 := by
    have := Real.cos_sq_add_sin_sq γ
    exact_mod_cast this
  have hprod :
      ((Real.cos γ : ℂ) • (1 : Mat2) - (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) • blochHiggs u) *
      ((Real.cos γ : ℂ) • (1 : Mat2) + (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) • blochHiggs u) = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul,
      blochHiggs_sq]
    have hcoeff :
        (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) *
        (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) * ((normSq u : ℂ) ^ 2) =
        -((Real.sin γ : ℂ) ^ 2) := by
      field_simp [hne]
      rw [Complex.I_sq]
      ring
    rw [show (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) *
          ((((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)) * ((normSq u : ℂ) ^ 2)) =
          -((Real.sin γ : ℂ) ^ 2) by rw [← mul_assoc]; exact hcoeff,
      mul_comm (Real.cos γ : ℂ) (((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ)),
      sub_add_eq_sub_sub, add_sub_cancel_right, ← sub_smul]
    have hsc : (Real.cos γ : ℂ) * (Real.cos γ : ℂ) - -((Real.sin γ : ℂ) ^ 2) = 1 := by
      linear_combination hcs
    rw [hsc, one_smul]
  refine ⟨by rw [hdag]; exact hprod, ?_⟩
  exact mul_eq_one_comm.mp (by rw [hdag]; exact hprod)

/-- **Foton = włókno Hopfa:** obrót `hopfRot γ u` wokół osi Blocha działa na parę Ziarna `u`
DOKŁADNIE jak mnożenie przez wspólną fazę `rot γ • u`! -/
theorem hopfRot_acts_as_phase (γ : ℝ) {u : SeedPair} (hu : normSq u ≠ 0) :
    spinorAct (hopfRot γ u) u = rot γ • u := by
  have hne : (normSq u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have hlin (c₁ c₂ : ℂ) (A B : Mat2) :
      spinorAct (c₁ • A + c₂ • B) u = c₁ • spinorAct A u + c₂ • spinorAct B u := by
    apply Prod.ext <;> simp [spinorAct, linearStep] <;> ring
  have h1 : spinorAct (1 : Mat2) u = u := by
    apply Prod.ext <;> simp [spinorAct, linearStep]
  unfold hopfRot
  rw [hlin, h1, blochHiggs_eigen_seed, smul_smul]
  have hc : ((Real.sin γ : ℂ) * Complex.I) / (normSq u : ℂ) * (normSq u : ℂ) =
      (Real.sin γ : ℂ) * Complex.I := div_mul_cancel₀ _ hne
  rw [hc, ← add_smul,
    show (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * Complex.I = rot γ by unfold rot; ring]

/-- **Brak masy Meissnera dla fotonu na kondensacie z wektora Blocha:**
obrót `hopfRot γ u` stabilizuje `blochHiggs u` tożsamościowo (`U Φ Uᴴ = Φ`), więc nieprzełamane
`U(1)` wzdłuż włókna Hopfa nie dostaje masy od kondensatu Higgsa! -/
theorem hopfRot_stabilizes_blochHiggs (γ : ℝ) {u : SeedPair} (hu : normSq u ≠ 0) :
    hopfRot γ u * blochHiggs u * (hopfRot γ u)ᴴ = blochHiggs u := by
  have hcomm : hopfRot γ u * blochHiggs u = blochHiggs u * hopfRot γ u := by
    unfold hopfRot
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [hcomm, Matrix.mul_assoc, (hopfRot_unitary γ hu).2, Matrix.mul_one]

/-! ### 2. 3D dublet Diraca–Wilsona `SU(2)` ze sprzężeniem Yukawy do pola Higgsa `Φ` -/

section Lattice
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

abbrev IsoSpinor : Type := Fin 2 → DiracSpinor
abbrev DoubletField (n : Fin 3 → ℕ) : Type := Sites n → IsoSpinor

/-- Działanie macierzy izospinowej `M ∈ M₂(ℂ)` na dublet 2-spinorów. -/
def isoActPair (M : Mat2) (ψ : Fin 2 → SeedPair) : Fin 2 → SeedPair :=
  fun i => (∑ j : Fin 2, M i j * (ψ j).1, ∑ j : Fin 2, M i j * (ψ j).2)

/-- Działanie macierzy izospinowej `M ∈ M₂(ℂ)` na dublet 4-spinorów Diraca. -/
def isoActSpinor (M : Mat2) (ψ : IsoSpinor) : IsoSpinor :=
  fun i => (isoActPair M (fun j => (ψ j).1) i, isoActPair M (fun j => (ψ j).2) i)

def jrDensity (ψ : IsoSpinor) : ℝ :=
  ∑ i : Fin 2, diracDensity (ψ i)

def jrInner (ψ φ : IsoSpinor) : ℂ :=
  ∑ i : Fin 2, diracInner (ψ i) (φ i)

def jrCovDiff (U : NonAbelianLinks n 2) (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair)
    (x : Sites n) : Fin 2 → SeedPair :=
  fun i => ((1 / 2 : ℂ)) •
    (isoActPair (U a x) (ψ (after a x)) i - isoActPair (U a (before a x))ᴴ (ψ (before a x)) i)

def jrWeylKin (s : ℝ) (U : NonAbelianLinks n 2) (ψ : Sites n → Fin 2 → SeedPair)
    (x : Sites n) : Fin 2 → SeedPair :=
  fun i => ∑ a : Fin 3, ((-(s : ℂ) * Complex.I)) • pauli a (jrCovDiff U a ψ x i)

def jrWilsonLap (U : NonAbelianLinks n 2) (ψ : Sites n → Fin 2 → SeedPair)
    (x : Sites n) : Fin 2 → SeedPair :=
  fun i => ∑ a : Fin 3,
    ((2 : ℂ) • ψ x i - isoActPair (U a x) (ψ (after a x)) i -
      isoActPair (U a (before a x))ᴴ (ψ (before a x)) i)

/-- **3D operator Diraca–Wilsona–Jackiwa–Rebbiego (`SU(2)` + chiralne sprzężenie Yukawy `i g_Y β γ⁵ Φ`):**
dokładnie dyskretny operator z `atak_wezly_1_4.py` (w bazie Weyla `i β γ⁵ (ψ_L, ψ_R) = (-i ψ_R, +i ψ_L)`). -/
def jrDiracH (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (Ψ : DoubletField n) (x : Sites n) : IsoSpinor :=
  let ψL : Sites n → Fin 2 → SeedPair := fun y j => (Ψ y j).1
  let ψR : Sites n → Fin 2 → SeedPair := fun y j => (Ψ y j).2
  fun i =>
    (jrWeylKin 1 U ψL x i + (m : ℂ) • ψR x i +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U ψR x i +
        ((-(gY : ℂ) * Complex.I)) • isoActPair (Φ x) (ψR x) i,
     jrWeylKin (-1) U ψR x i + (m : ℂ) • ψL x i +
        ((r / 2 : ℝ) : ℂ) • jrWilsonLap U ψL x i +
        (((gY : ℂ) * Complex.I)) • isoActPair (Φ x) (ψL x) i)

omit [∀ a, NeZero (n a)] in
private theorem isoActPair_mul (A B : Mat2) (ψ : Fin 2 → SeedPair) :
    isoActPair (A * B) ψ = isoActPair A (isoActPair B ψ) := by
  funext i
  apply Prod.ext <;>
  · simp only [isoActPair, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

omit [∀ a, NeZero (n a)] in
private theorem pauli_isoActPair (a : Fin 3) (M : Mat2) (ψ : Fin 2 → SeedPair) (i : Fin 2) :
    pauli a (isoActPair M ψ i) = isoActPair M (fun j => pauli a (ψ j)) i := by
  fin_cases a <;>
  · apply Prod.ext <;>
    · simp only [pauli, linearStep, isoActPair, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring

omit [∀ a, NeZero (n a)] in
private theorem pairInner_isoActPair_right (M : Mat2) (u v : Fin 2 → SeedPair) :
    (∑ i : Fin 2, pairInner (u i) (isoActPair M v i)) =
      ∑ i : Fin 2, ∑ j : Fin 2, M i j * pairInner (u i) (v j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pairInner, isoActPair, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

omit [∀ a, NeZero (n a)] in
private theorem pairInner_isoActPair_adj (M : Mat2) (u v : Fin 2 → SeedPair) :
    (∑ i : Fin 2, pairInner (u i) (isoActPair M v i)) =
      ∑ j : Fin 2, pairInner (isoActPair Mᴴ u j) (v j) := by
  rw [pairInner_isoActPair_right, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pairInner, isoActPair, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, ← Finset.sum_add_distrib, star_star]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [∀ a, NeZero (n a)] in
/-- `pairInner` jest addytywne w lewym argumencie. [Fala 11, poprawka wykonawcy; kopia z `L5_LatticeQCD`] -/
private theorem pairInner_add_left (u v w : SeedPair) :
    pairInner (u + v) w = pairInner u w + pairInner v w := by
  simp only [pairInner, Prod.fst_add, Prod.snd_add, star_add]
  ring

omit [∀ a, NeZero (n a)] in
/-- `pairInner` jest addytywne (różnica) w lewym argumencie. [Fala 11, poprawka wykonawcy] -/
private theorem pairInner_sub_left (u v w : SeedPair) :
    pairInner (u - v) w = pairInner u w - pairInner v w := by
  simp only [pairInner, Prod.fst_sub, Prod.snd_sub, star_sub]
  ring

omit [∀ a, NeZero (n a)] in
/-- `pairInner` komutuje ze skończoną sumą w prawym argumencie. [Fala 11, poprawka wykonawcy] -/
private theorem pairInner_sum_right {ι : Type*} (s : Finset ι) (u : SeedPair) (f : ι → SeedPair) :
    pairInner u (∑ k ∈ s, f k) = ∑ k ∈ s, pairInner u (f k) := by
  simp only [pairInner, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum, Finset.sum_add_distrib]

omit [∀ a, NeZero (n a)] in
/-- `pairInner` komutuje ze skończoną sumą w lewym argumencie. [Fala 11, poprawka wykonawcy] -/
private theorem pairInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → SeedPair) (v : SeedPair) :
    pairInner (∑ k ∈ s, f k) v = ∑ k ∈ s, pairInner (f k) v := by
  simp only [pairInner, Prod.fst_sum, Prod.snd_sum, star_sum, Finset.sum_mul, Finset.sum_add_distrib]

/-- **Hermitowskość 3D operatora Jackiwa–Rebbiego (`jrDiracH`):**
zachodzi na dowolnym 3-torusie `Sites n` dla DOWOLNEGO pola łączy `U` i każdego hermitowskiego `Φ`
(w szczególności `Φ x = blochHiggs (u x)` z Ziarna `L0`!). -/
theorem jrDiracH_hermitian (m r gY : ℝ) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (Ψ Ψ' : DoubletField n) :
    (∑ x : Sites n, jrInner (Ψ x) (jrDiracH m r gY U Φ Ψ' x)) =
      ∑ x : Sites n, jrInner (jrDiracH m r gY U Φ Ψ x) (Ψ' x) := by
  have hKin (s : ℝ) (u v : Sites n → Fin 2 → SeedPair) :
      (∑ x : Sites n, ∑ i : Fin 2, pairInner (u x i) (jrWeylKin s U v x i)) =
        ∑ x : Sites n, ∑ i : Fin 2, pairInner (jrWeylKin s U u x i) (v x i) := by
    have hAxis (a : Fin 3) :
        (∑ x : Sites n, ∑ i : Fin 2,
          pairInner (u x i) ((-(s : ℂ) * Complex.I) • pauli a (jrCovDiff U a v x i))) =
        (∑ x : Sites n, ∑ i : Fin 2,
          pairInner ((-(s : ℂ) * Complex.I) • pauli a (jrCovDiff U a u x i)) (v x i)) := by
      have hL :
          (∑ x : Sites n, ∑ i : Fin 2,
            pairInner (u x i) ((-(s : ℂ) * Complex.I) • pauli a (jrCovDiff U a v x i))) =
          ((-(s : ℂ) * Complex.I) * (1 / 2 : ℂ)) *
            ((∑ x : Sites n, ∑ i : Fin 2,
                pairInner (u x i) (isoActPair (U a x) (fun j => pauli a (v (after a x) j)) i)) -
             (∑ x : Sites n, ∑ i : Fin 2,
                pairInner (u x i) (isoActPair (U a (before a x))ᴴ (fun j => pauli a (v (before a x) j)) i))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [jrCovDiff, pauli_smul, pauli_sub, pauli_isoActPair,
          pairInner_smul_right, pairInner_sub_right]
        ring
      have hR :
          (∑ x : Sites n, ∑ i : Fin 2,
            pairInner ((-(s : ℂ) * Complex.I) • pauli a (jrCovDiff U a u x i)) (v x i)) =
          ((s : ℂ) * Complex.I * (1 / 2 : ℂ)) *
            ((∑ x : Sites n, ∑ i : Fin 2,
                pairInner (isoActPair (U a x) (fun j => pauli a (u (after a x) j)) i) (v x i)) -
             (∑ x : Sites n, ∑ i : Fin 2,
                pairInner (isoActPair (U a (before a x))ᴴ (fun j => pauli a (u (before a x) j)) i) (v x i))) := by
        have hst : star (-(s : ℂ) * Complex.I) * star (1 / 2 : ℂ) = (s : ℂ) * Complex.I * (1 / 2 : ℂ) := by
          simp only [star_mul', star_neg, star_div₀, star_one, star_ofNat, Complex.star_def,
            Complex.conj_ofReal, Complex.conj_I]
          ring
        simp only [jrCovDiff, pauli_smul, pauli_sub, pauli_isoActPair,
          pairInner_smul_left, pairInner_sub_left, Finset.sum_sub_distrib, ← Finset.mul_sum,
          mul_sub]
        rw [← mul_assoc, ← mul_assoc, hst]
      have h1 :
          (∑ x : Sites n, ∑ i : Fin 2,
            pairInner (u x i) (isoActPair (U a x) (fun j => pauli a (v (after a x) j)) i)) =
          (∑ x : Sites n, ∑ i : Fin 2,
            pairInner (isoActPair (U a (before a x))ᴴ (fun j => pauli a (u (before a x) j)) i) (v x i)) := by
        rw [← Equiv.sum_comp (translation (n := n) a).symm]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (∑ i : Fin 2, pairInner (u (before a x) i)
          (isoActPair (U a (before a x)) (fun j => pauli a (v (after a (before a x)) j)) i)) = _
        rw [after_before, pairInner_isoActPair_adj]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pauli_hermitian, pauli_isoActPair]
      have h2 :
          (∑ x : Sites n, ∑ i : Fin 2,
            pairInner (u x i) (isoActPair (U a (before a x))ᴴ (fun j => pauli a (v (before a x) j)) i)) =
          (∑ x : Sites n, ∑ i : Fin 2,
            pairInner (isoActPair (U a x) (fun j => pauli a (u (after a x) j)) i) (v x i)) := by
        rw [← Equiv.sum_comp (translation (n := n) a)]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (∑ i : Fin 2, pairInner (u (after a x) i)
          (isoActPair (U a (before a (after a x)))ᴴ (fun j => pauli a (v (before a (after a x)) j)) i)) = _
        rw [before_after, pairInner_isoActPair_adj, Matrix.conjTranspose_conjTranspose]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pauli_hermitian, pauli_isoActPair]
      rw [hL, hR, h1, h2]
      ring
    calc (∑ x : Sites n, ∑ i : Fin 2, pairInner (u x i) (jrWeylKin s U v x i))
        = ∑ a : Fin 3, ∑ x : Sites n, ∑ i : Fin 2,
            pairInner (u x i) ((-(s : ℂ) * Complex.I) • pauli a (jrCovDiff U a v x i)) := by
          simp only [jrWeylKin, pairInner_sum_right]
          symm
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ x : Sites n, ∑ i : Fin 2,
            pairInner ((-(s : ℂ) * Complex.I) • pauli a (jrCovDiff U a u x i)) (v x i) :=
          Finset.sum_congr rfl fun a _ => hAxis a
      _ = ∑ x : Sites n, ∑ i : Fin 2, pairInner (jrWeylKin s U u x i) (v x i) := by
          simp only [jrWeylKin, pairInner_sum_left]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hWil (u v : Sites n → Fin 2 → SeedPair) :
      (∑ x : Sites n, ∑ i : Fin 2, pairInner (u x i) (jrWilsonLap U v x i)) =
        ∑ x : Sites n, ∑ i : Fin 2, pairInner (jrWilsonLap U u x i) (v x i) := by
    have hAxis (a : Fin 3) :
        (∑ x : Sites n, ∑ i : Fin 2,
          pairInner (u x i) ((2 : ℂ) • v x i - isoActPair (U a x) (v (after a x)) i -
            isoActPair (U a (before a x))ᴴ (v (before a x)) i)) =
        (∑ x : Sites n, ∑ i : Fin 2,
          pairInner ((2 : ℂ) • u x i - isoActPair (U a x) (u (after a x)) i -
            isoActPair (U a (before a x))ᴴ (u (before a x)) i) (v x i)) := by
      have h1 :
          (∑ x : Sites n, ∑ i : Fin 2, pairInner (u x i) (isoActPair (U a x) (v (after a x)) i)) =
          (∑ x : Sites n, ∑ i : Fin 2, pairInner (isoActPair (U a (before a x))ᴴ (u (before a x)) i) (v x i)) := by
        rw [← Equiv.sum_comp (translation (n := n) a).symm]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (∑ i : Fin 2, pairInner (u (before a x) i) (isoActPair (U a (before a x)) (v (after a (before a x))) i)) = _
        rw [after_before, pairInner_isoActPair_adj]
      have h2 :
          (∑ x : Sites n, ∑ i : Fin 2, pairInner (u x i) (isoActPair (U a (before a x))ᴴ (v (before a x)) i)) =
          (∑ x : Sites n, ∑ i : Fin 2, pairInner (isoActPair (U a x) (u (after a x)) i) (v x i)) := by
        rw [← Equiv.sum_comp (translation (n := n) a)]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (∑ i : Fin 2, pairInner (u (after a x) i) (isoActPair (U a (before a (after a x)))ᴴ (v (before a (after a x))) i)) = _
        rw [before_after, pairInner_isoActPair_adj, Matrix.conjTranspose_conjTranspose]
      simp only [pairInner_sub_right, pairInner_sub_left, pairInner_smul_right, pairInner_smul_left,
        star_ofNat, Finset.sum_sub_distrib, h1, h2]
      ring
    calc (∑ x : Sites n, ∑ i : Fin 2, pairInner (u x i) (jrWilsonLap U v x i))
        = ∑ a : Fin 3, ∑ x : Sites n, ∑ i : Fin 2,
            pairInner (u x i) ((2 : ℂ) • v x i - isoActPair (U a x) (v (after a x)) i -
              isoActPair (U a (before a x))ᴴ (v (before a x)) i) := by
          simp only [jrWilsonLap, pairInner_sum_right]
          symm
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ x : Sites n, ∑ i : Fin 2,
            pairInner ((2 : ℂ) • u x i - isoActPair (U a x) (u (after a x)) i -
              isoActPair (U a (before a x))ᴴ (u (before a x)) i) (v x i) :=
          Finset.sum_congr rfl fun a _ => hAxis a
      _ = ∑ x : Sites n, ∑ i : Fin 2, pairInner (jrWilsonLap U u x i) (v x i) := by
          simp only [jrWilsonLap, pairInner_sum_left]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hYuk (x : Sites n) :
      (∑ i : Fin 2, pairInner (Ψ x i).1 ((-(gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ' x j).2) i)) +
      (∑ i : Fin 2, pairInner (Ψ x i).2 (((gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ' x j).1) i)) =
      (∑ i : Fin 2, pairInner (((gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ x j).1) i) (Ψ' x i).2) +
      (∑ i : Fin 2, pairInner ((-(gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ x j).2) i) (Ψ' x i).1) := by
    have h1 :
        (∑ i : Fin 2, pairInner (Ψ x i).1 ((-(gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ' x j).2) i)) =
        (∑ i : Fin 2, pairInner (((gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ x j).1) i) (Ψ' x i).2) := by
      simp only [pairInner_smul_right, pairInner_smul_left, ← Finset.mul_sum,
        star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      rw [pairInner_isoActPair_adj, hΦ x]
      ring
    have h2 :
        (∑ i : Fin 2, pairInner (Ψ x i).2 (((gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ' x j).1) i)) =
        (∑ i : Fin 2, pairInner ((-(gY : ℂ) * Complex.I) • isoActPair (Φ x) (fun j => (Ψ x j).2) i) (Ψ' x i).1) := by
      simp only [pairInner_smul_right, pairInner_smul_left, ← Finset.mul_sum,
        star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      rw [pairInner_isoActPair_adj, hΦ x]
      ring
    rw [h1, h2]
  simp only [jrInner, diracInner, jrDiracH, pairInner_add_right, pairInner_add_left,
    pairInner_smul_right, pairInner_smul_left, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hKin 1 (fun y j => (Ψ y j).1) (fun y j => (Ψ' y j).1),
      hKin (-1) (fun y j => (Ψ y j).2) (fun y j => (Ψ' y j).2),
      hWil (fun y j => (Ψ y j).1) (fun y j => (Ψ' y j).2),
      hWil (fun y j => (Ψ y j).2) (fun y j => (Ψ' y j).1)]
  have hYukSum :
      (∑ x : Sites n, ∑ i : Fin 2, (-(gY : ℂ) * Complex.I) * pairInner (Ψ x i).1 (isoActPair (Φ x) (fun j => (Ψ' x j).2) i)) +
      (∑ x : Sites n, ∑ i : Fin 2, ((gY : ℂ) * Complex.I) * pairInner (Ψ x i).2 (isoActPair (Φ x) (fun j => (Ψ' x j).1) i)) =
      (∑ x : Sites n, ∑ i : Fin 2, star ((gY : ℂ) * Complex.I) * pairInner (isoActPair (Φ x) (fun j => (Ψ x j).1) i) (Ψ' x i).2) +
      (∑ x : Sites n, ∑ i : Fin 2, star (-(gY : ℂ) * Complex.I) * pairInner (isoActPair (Φ x) (fun j => (Ψ x j).2) i) (Ψ' x i).1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa only [pairInner_smul_right, pairInner_smul_left] using hYuk x
  simp only [← Finset.mul_sum, Complex.star_def] at hYukSum
  linear_combination hYukSum

/-- **Pełna lokalna kowariancja cechowania `SU(2)` operatora Jackiwa–Rebbiego (`jrDiracH`):**
przy jednoczesnej transformacji `U_a(x) ↦ G(x) U_a(x) G(x+a)ᴴ`, `Φ(x) ↦ G(x) Φ(x) G(x)ᴴ`
(co dla `Φ x = blochHiggs (u x)` wynika wprost z `blochHiggs_su2_adjoint_covariant`!)
i `Ψ(x) ↦ G(x) Ψ(x)` operator `jrDiracH` przekształca się dokładnie kowariantnie. -/
theorem jrDiracH_su2_gauge_covariant (m r gY : ℝ) (G : GaugeField n 2)
    (hG : ∀ x, IsUnitaryMat (G x))
    (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) (Ψ : DoubletField n) (x : Sites n) :
    jrDiracH m r gY (nonAbelianGaugeTransform G U) (fun y => G y * Φ y * (G y)ᴴ)
      (fun y => isoActSpinor (G y) (Ψ y)) x =
    isoActSpinor (G x) (jrDiracH m r gY U Φ Ψ x) := by
  have hAdd (M : Mat2) (u v : Fin 2 → SeedPair) (i : Fin 2) :
      isoActPair M (fun j => u j + v j) i = isoActPair M u i + isoActPair M v i := by
    apply Prod.ext <;> simp [isoActPair, mul_add, Finset.sum_add_distrib]
  have hSub (M : Mat2) (u v : Fin 2 → SeedPair) (i : Fin 2) :
      isoActPair M (fun j => u j - v j) i = isoActPair M u i - isoActPair M v i := by
    apply Prod.ext <;> simp [isoActPair, mul_sub, Finset.sum_sub_distrib]
  have hSmul (M : Mat2) (c : ℂ) (u : Fin 2 → SeedPair) (i : Fin 2) :
      isoActPair M (fun j => c • u j) i = c • isoActPair M u i := by
    apply Prod.ext <;>
    · simp only [isoActPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hSum (M : Mat2) (f : Fin 3 → Fin 2 → SeedPair) (i : Fin 2) :
      isoActPair M (fun j => ∑ a : Fin 3, f a j) i = ∑ a : Fin 3, isoActPair M (f a) i := by
    apply Prod.ext <;>
    · simp only [isoActPair, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
  have hFwd (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
      isoActPair (nonAbelianGaugeTransform G U a x) (fun j => isoActPair (G (after a x)) (ψ (after a x)) j) =
      isoActPair (G x) (isoActPair (U a x) (ψ (after a x))) := by
    unfold nonAbelianGaugeTransform
    rw [← isoActPair_mul, ← isoActPair_mul]
    congr 1
    calc G x * U a x * (G (after a x))ᴴ * G (after a x)
        = G x * U a x * ((G (after a x))ᴴ * G (after a x)) := by simp only [Matrix.mul_assoc]
      _ = G x * U a x := by rw [(hG _).1, Matrix.mul_one]
  have hBwd (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
      isoActPair (nonAbelianGaugeTransform G U a (before a x))ᴴ
        (fun j => isoActPair (G (before a x)) (ψ (before a x)) j) =
      isoActPair (G x) (isoActPair (U a (before a x))ᴴ (ψ (before a x))) := by
    unfold nonAbelianGaugeTransform
    rw [← isoActPair_mul, ← isoActPair_mul]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, after_before, Matrix.mul_assoc]
    rw [(hG _).1, Matrix.mul_one]
  have hPhi (ψ : Fin 2 → SeedPair) :
      isoActPair (G x * Φ x * (G x)ᴴ) (isoActPair (G x) ψ) = isoActPair (G x) (isoActPair (Φ x) ψ) := by
    rw [← isoActPair_mul, ← isoActPair_mul]
    congr 1
    calc G x * Φ x * (G x)ᴴ * G x = G x * Φ x * ((G x)ᴴ * G x) := by simp only [Matrix.mul_assoc]
      _ = G x * Φ x := by rw [(hG x).1, Matrix.mul_one]
  have hCov (a : Fin 3) (ψ : Sites n → Fin 2 → SeedPair) :
      jrCovDiff (nonAbelianGaugeTransform G U) a (fun y => isoActPair (G y) (ψ y)) x =
      isoActPair (G x) (jrCovDiff U a ψ x) := by
    funext i; unfold jrCovDiff; rw [hFwd, hBwd, ← hSub, ← hSmul]
  have hKin (s : ℝ) (ψ : Sites n → Fin 2 → SeedPair) :
      jrWeylKin s (nonAbelianGaugeTransform G U) (fun y => isoActPair (G y) (ψ y)) x =
      isoActPair (G x) (jrWeylKin s U ψ x) := by
    funext i; unfold jrWeylKin; rw [hSum]
    refine Finset.sum_congr rfl fun a _ => by rw [hCov, pauli_isoActPair, ← hSmul]
  have hWil (ψ : Sites n → Fin 2 → SeedPair) :
      jrWilsonLap (nonAbelianGaugeTransform G U) (fun y => isoActPair (G y) (ψ y)) x =
      isoActPair (G x) (jrWilsonLap U ψ x) := by
    funext i; unfold jrWilsonLap; rw [hSum]
    refine Finset.sum_congr rfl fun a _ => by rw [hFwd, hBwd, ← hSmul, ← hSub, ← hSub]
  funext i
  apply Prod.ext
  · change jrWeylKin 1 (nonAbelianGaugeTransform G U) (fun y => isoActPair (G y) (fun j => (Ψ y j).1)) x i +
      (m : ℂ) • isoActPair (G x) (fun j => (Ψ x j).2) i +
      ((r / 2 : ℝ) : ℂ) • jrWilsonLap (nonAbelianGaugeTransform G U)
        (fun y => isoActPair (G y) (fun j => (Ψ y j).2)) x i +
      ((-(gY : ℂ) * Complex.I)) • isoActPair (G x * Φ x * (G x)ᴴ) (isoActPair (G x) (fun j => (Ψ x j).2)) i = _
    rw [hKin, hWil, hPhi, ← hSmul, ← hSmul, ← hSmul, ← hAdd, ← hAdd, ← hAdd]; rfl
  · change jrWeylKin (-1) (nonAbelianGaugeTransform G U) (fun y => isoActPair (G y) (fun j => (Ψ y j).2)) x i +
      (m : ℂ) • isoActPair (G x) (fun j => (Ψ x j).1) i +
      ((r / 2 : ℝ) : ℂ) • jrWilsonLap (nonAbelianGaugeTransform G U)
        (fun y => isoActPair (G y) (fun j => (Ψ y j).1)) x i +
      (((gY : ℂ) * Complex.I)) • isoActPair (G x * Φ x * (G x)ᴴ) (isoActPair (G x) (fun j => (Ψ x j).1)) i = _
    rw [hKin, hWil, hPhi, ← hSmul, ← hSmul, ← hSmul, ← hAdd, ← hAdd, ← hAdd]; rfl

/-- **Zachowanie całkowitej normy fermionowej w ewolucji Jackiwa–Rebbiego (`∂_t Ψ = -i jrDiracH Ψ`):**
zachodzi także w dowolnie zmiennym w czasie tle `(U t, Φ t)` (w tym w dynamicznym monopolu!). -/
theorem jr_norm_conserved (m r gY : ℝ)
    (U : ℝ → NonAbelianLinks n 2) (Φ : ℝ → Sites n → Mat2)
    (hΦ : ∀ t x, (Φ t x)ᴴ = Φ t x)
    (Ψ : ℝ → DoubletField n)
    (hDyn : ∀ t x i,
      HasDerivAt (fun s => (Ψ s x i).1.1) (-Complex.I * (jrDiracH m r gY (U t) (Φ t) (Ψ t) x i).1.1) t ∧
      HasDerivAt (fun s => (Ψ s x i).1.2) (-Complex.I * (jrDiracH m r gY (U t) (Φ t) (Ψ t) x i).1.2) t ∧
      HasDerivAt (fun s => (Ψ s x i).2.1) (-Complex.I * (jrDiracH m r gY (U t) (Φ t) (Ψ t) x i).2.1) t ∧
      HasDerivAt (fun s => (Ψ s x i).2.2) (-Complex.I * (jrDiracH m r gY (U t) (Φ t) (Ψ t) x i).2.2) t)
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
          (2 * (diracInner (Ψ t x i) (jrDiracH m r gY (U t) (Φ t) (Ψ t) x i)).im) t := by
      obtain ⟨h11, h12, h21, h22⟩ := hDyn t x i
      have d1 := ((hsq h11).add (hsq h12)).add ((hsq h21).add (hsq h22))
      have hEq : (fun s => diracDensity (Ψ s x i)) =
          fun s => (‖(Ψ s x i).1.1‖ ^ 2 + ‖(Ψ s x i).1.2‖ ^ 2) +
                   (‖(Ψ s x i).2.1‖ ^ 2 + ‖(Ψ s x i).2.2‖ ^ 2) := by funext s; rfl
      rw [hEq]
      refine d1.congr_deriv ?_
      have hImRe (z w : ℂ) : (star z * (-Complex.I * w)).re = (star z * w).im := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im]; ring
      simp only [diracInner, pairInner, Complex.add_im, hImRe]; ring
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hpt x i).congr_deriv ?_
    have hstar :
        star (∑ x : Sites n, jrInner (Ψ t x) (jrDiracH m r gY (U t) (Φ t) (Ψ t) x)) =
          ∑ x : Sites n, jrInner (Ψ t x) (jrDiracH m r gY (U t) (Φ t) (Ψ t) x) := by
      rw [star_sum]
      have heq :
          (∑ x : Sites n, star (jrInner (Ψ t x) (jrDiracH m r gY (U t) (Φ t) (Ψ t) x))) =
          ∑ x : Sites n, jrInner (jrDiracH m r gY (U t) (Φ t) (Ψ t) x) (Ψ t x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [jrInner, star_sum, diracInner, star_add, pairInner_conj]
      rw [heq, ← jrDiracH_hermitian m r gY (U t) (Φ t) (hΦ t)]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    have him0 : (∑ x : Sites n, jrInner (Ψ t x) (jrDiracH m r gY (U t) (Φ t) (Ψ t) x)).im = 0 := by linarith
    simp only [jrInner, Complex.im_sum, ← Finset.mul_sum] at him0 ⊢
    linarith
  exact is_const_of_deriv_eq_zero
    (fun s => (hrate s).differentiableAt) (fun s => (hrate s).deriv) u v

end Lattice

#print axioms blochHiggs_hermitian
#print axioms blochHiggs_traceless
#print axioms blochHiggs_sq
#print axioms blochHiggs_eigen_seed
#print axioms blochHiggs_hopf_phase_invariant
#print axioms blochHiggs_su2_adjoint_covariant
#print axioms hopfRot_unitary
#print axioms hopfRot_acts_as_phase
#print axioms hopfRot_stabilizes_blochHiggs
#print axioms jrDiracH_hermitian
#print axioms jrDiracH_su2_gauge_covariant
#print axioms jr_norm_conserved

end SeedCore.L5_BlochHiggsJackiwRebbi

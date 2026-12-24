import SeedCore.L7_SeedUniverse
import SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge
import SeedCore.Bridges.Hilbert_PauliQubit_Bridge

/-!
# SeedCore.L8_LegacyCompat — Jednokierunkowy Adapter Zgodności Wstecznej

**Reguła architektoniczna (z `01_ARCHITEKTURA_UNIFIKACJI_SEED.txt`):**
Ten moduł jest JEDNOKIERUNKOWY — wolno mu importować `L7_SeedUniverse` oraz starsze mosty,
natomiast ŻADEN moduł rdzenia `L0–L7` nie może importować `L8_LegacyCompat`.

Wersja audytowa 4b (zamyka Uwagę audytową 5 z `11_RAPORT_FALA4_FINALNY.txt`):
1. **`box240EquivSites : L2_Memory240.Box240 ≃ Sites boxDims`** — jawna bijekcja utożsamiająca
   `Box240` (`Fin 6 × Fin 4 × Fin 10`) z kanoniczną kratą `Sites boxDims`, zachowująca kroki
   `stepX ↔ after 0`, `stepY ↔ after 1`, `stepZ ↔ after 2`.
2. **`seedPairEquivFin2 : L0_Seed.SeedPair ≃ (Fin 2 → ℂ)`** — izometria z reprezentacją kubitową
   `Fin 2 → ℂ`, splatanie `L4_DiracMaxwellBridge.pauli` ze standardowymi macierzami `pauliMat`
   oraz **bezpośredni most do rzeczywistych definicji `Fin 2 → Fin 2 → ℂ` z `Hilbert_PauliQubit_Bridge`**
   (`matAct2_eq_mulVec`, `pauliXMat_eq_pauliMat0`, `unitaryQMat_mulVec_eq_Q`).
3. **`diracSpinorEquivFin4 : DiracSpinor ≃ (Fin 4 → ℂ)`** i **`diracSpinorEquivQuad`** —
   izometrie łączące `DiracSpinor` z reprezentacjami 4-składowymi (`Fin 4 → ℂ` i `ℂ × ℂ × ℂ × ℂ`).
4. **Uzgodnienie konwencji chiralności i bazy Diraca:**
   - `weylSwap` splata `L4_DiracMaxwellBridge.diracSymbol` z `TDM240_ContinuumDiracWalk_Bridge.seedWeylDiracOp`.
   - `weylToDiracBasis` przenosi `diracSymbol` izometrycznie do standardowej bazy Diraca.
5. **`legacyMatEquiv (N : ℕ) : (Fin N → Fin N → ℂ) ≃ Matrix (Fin N) (Fin N) ℂ`** —
   kanoniczny interfejs zgodności dla archiwalnych definicji macierzy typu `Fin N → Fin N → ℂ`
   (`Mat4C`, `OpC N`, `MacierzC N` spoza pakietu `SeedCore`), bezpośrednio zweryfikowany na
   istniejących definicjach `Hilbert_PauliQubit_Bridge` (`matAct2`, `pauliXMat`, `unitaryQMat`).

UWAGA: SZKIC do lokalnej kompilacji pod `leanprover/lean4:v4.37.0-rc1` z `-DwarningAsError=true`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace SeedCore.L8_LegacyCompat

open SeedCore L0_Seed L2_Memory240
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.Bridges.TDM240_ContinuumDiracWalk_Bridge
open SeedCore.Bridges.Hilbert_PauliQubit_Bridge
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L6_UnifiedGates
open SeedCore.L7_SeedUniverse
open Matrix
open scoped BigOperators

/-! ### 1. Kanoniczna równoważność kraty `Box240 ≃ Sites boxDims` -/

def box240ToSites (x : Box240) : Sites boxDims
  | ⟨0, _⟩ => x.1
  | ⟨1, _⟩ => x.2.1
  | ⟨2, _⟩ => x.2.2

def sitesToBox240 (s : Sites boxDims) : Box240 :=
  (s 0, s 1, s 2)

def box240EquivSites : Box240 ≃ Sites boxDims where
  toFun := box240ToSites
  invFun := sitesToBox240
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv s := by
    funext a
    fin_cases a <;> rfl

theorem box240EquivSites_stepX (x : Box240) :
    box240EquivSites (stepX x) = after 0 (box240EquivSites x) := by
  funext a
  fin_cases a
  · apply Fin.ext
    change (x.1.val + 1) % 6 = (x.1 + (1 : Fin 6)).val
    rw [Fin.val_add]
    simp
  · rfl
  · rfl

theorem box240EquivSites_stepY (x : Box240) :
    box240EquivSites (stepY x) = after 1 (box240EquivSites x) := by
  funext a
  fin_cases a
  · rfl
  · apply Fin.ext
    change (x.2.1.val + 1) % 4 = (x.2.1 + (1 : Fin 4)).val
    rw [Fin.val_add]
    simp
  · rfl

theorem box240EquivSites_stepZ (x : Box240) :
    box240EquivSites (stepZ x) = after 2 (box240EquivSites x) := by
  funext a
  fin_cases a
  · rfl
  · rfl
  · apply Fin.ext
    change (x.2.2.val + 1) % 10 = (x.2.2 + (1 : Fin 10)).val
    rw [Fin.val_add]
    simp

/-! ### 2. Izometria `SeedPair ≃ (Fin 2 → ℂ)` i macierze Pauliego w `Matrix (Fin 2) (Fin 2) ℂ` -/

def seedPairEquivFin2 : SeedPair ≃ (Fin 2 → ℂ) :=
  ketEquiv.symm

theorem seedPairEquivFin2_isometry (u : SeedPair) :
    (∑ i : Fin 2, ‖seedPairEquivFin2 u i‖ ^ 2) = normSq u := by
  have hK : seedPairEquivFin2 u = pairToKet u := rfl
  rw [hK]
  simp [pairToKet, normSq, Fin.sum_univ_two]

def pauliMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match a.val, i.val, j.val with
    | 0, 0, 1 => 1 | 0, 1, 0 => 1
    | 1, 0, 1 => -Complex.I | 1, 1, 0 => Complex.I
    | 2, 0, 0 => 1 | 2, 1, 1 => -1
    | _, _, _ => 0

theorem pauliMat_hermitian (a : Fin 3) : (pauliMat a)ᴴ = pauliMat a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.conjTranspose_apply, Complex.conj_I]

theorem pauliMat_sq (a : Fin 3) : pauliMat a * pauliMat a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliMat_mulVec_eq_pauli (a : Fin 3) (u : SeedPair) :
    pauliMat a *ᵥ seedPairEquivFin2 u = seedPairEquivFin2 (pauli a u) := by
  have hK : ∀ v : SeedPair, seedPairEquivFin2 v = pairToKet v := fun _ => rfl
  rw [hK, hK]
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [pauliMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pairToKet, pauli, linearStep]

/-! ### 3. Izometrie 4-spinorów oraz uzgodnienie konwencji chiralności i bazy Diraca -/

def diracSpinorEquivQuad : DiracSpinor ≃ (ℂ × ℂ × ℂ × ℂ) where
  toFun ψ := (ψ.1.1, ψ.1.2, ψ.2.1, ψ.2.2)
  invFun q := ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

def diracSpinorEquivFin4 : DiracSpinor ≃ (Fin 4 → ℂ) where
  toFun ψ := fun
    | ⟨0, _⟩ => ψ.1.1
    | ⟨1, _⟩ => ψ.1.2
    | ⟨2, _⟩ => ψ.2.1
    | ⟨3, _⟩ => ψ.2.2
  invFun v := ((v 0, v 1), (v 2, v 3))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

theorem diracSpinorEquivFin4_isometry (ψ : DiracSpinor) :
    (∑ i : Fin 4, ‖diracSpinorEquivFin4 ψ i‖ ^ 2) = diracDensity ψ := by
  simp only [Fin.sum_univ_four, diracSpinorEquivFin4, Equiv.coe_fn_mk, diracDensity, normSq]
  ring

/-- Zamiana chiralności `L ↔ R` godząca konwencję `L4_DiracMaxwellBridge` z `TDM240_ContinuumDiracWalk_Bridge`. -/
def weylSwap : DiracSpinor ≃ₗ[ℂ] DiracSpinor where
  toFun ψ := (ψ.2, ψ.1)
  invFun ψ := (ψ.2, ψ.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Uzgodnienie konwencji chiralności (`L4` ↔ `TDM240`):**
zamiana `weylSwap` splata dokładnie `L4_DiracMaxwellBridge.diracSymbol` z
`TDM240_ContinuumDiracWalk_Bridge.seedWeylDiracOp` na pędach kratowych `sin (p a)`. -/
theorem weylSwap_intertwines_diracSymbol_and_tdm240 (m : ℝ) (p : Fin 3 → ℝ) (ψ : DiracSpinor) :
    weylSwap (diracSymbol m p ψ) =
      seedWeylDiracOp (Real.sin (p 0)) (Real.sin (p 1)) (Real.sin (p 2)) m (weylSwap ψ) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [weylSwap, diracSymbol, seedWeylDiracOp, Fin.sum_univ_three, pauli, linearStep] <;>
    ring

/-- Unitarna transformacja z bazy chiralnej Weyla (`L4`) do standardowej bazy Diraca
(`(ψ_L, ψ_R) ↦ (1/√2)(ψ_L + ψ_R, ψ_L - ψ_R)`). -/
def weylToDiracBasis (ψ : DiracSpinor) : DiracSpinor :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  (c • (ψ.1 + ψ.2), c • (ψ.1 - ψ.2))

theorem weylToDiracBasis_isometry (ψ : DiracSpinor) :
    diracDensity (weylToDiracBasis ψ) = diracDensity ψ := by
  have hs2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, hs2]
  have hpar (z w : ℂ) : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  unfold weylToDiracBasis diracDensity normSq
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
  linarith [hpar ψ.1.1 ψ.2.1, hpar ψ.1.2 ψ.2.2]

/-- W standardowej bazie Diraca operator `diracSymbol` przyjmuje postać
`H_D(u, v) = (m u + (σ·sin p) v, (σ·sin p) u - m v)` (diagonalna masa `β`, antydiagonalny pęd `α·p`). -/
theorem weylToDiracBasis_diracSymbol (m : ℝ) (p : Fin 3 → ℝ) (ψ : DiracSpinor) :
    let φ := weylToDiracBasis ψ
    weylToDiracBasis (diracSymbol m p ψ) =
      ((m : ℂ) • φ.1 + ∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a φ.2,
       (∑ a : Fin 3, (Real.sin (p a) : ℂ) • pauli a φ.1) - (m : ℂ) • φ.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp [weylToDiracBasis, diracSymbol, Fin.sum_univ_three, pauli, linearStep] <;>
    ring

/-! ### 4. Most dla funkcji macierzowych `Fin N → Fin N → ℂ` (w tym `Hilbert_PauliQubit_Bridge`) -/

def legacyMatEquiv (N : ℕ) : (Fin N → Fin N → ℂ) ≃ Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of

def legacyMatMul {N : ℕ} (A B : Fin N → Fin N → ℂ) : Fin N → Fin N → ℂ :=
  fun i j => ∑ k : Fin N, A i k * B k j

def legacyMatDag {N : ℕ} (A : Fin N → Fin N → ℂ) : Fin N → Fin N → ℂ :=
  fun i j => star (A j i)

def legacyMatTrace {N : ℕ} (A : Fin N → Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, A i i

theorem legacyMatEquiv_mul {N : ℕ} (A B : Fin N → Fin N → ℂ) :
    legacyMatEquiv N (legacyMatMul A B) = legacyMatEquiv N A * legacyMatEquiv N B := by
  ext i j
  simp [legacyMatEquiv, legacyMatMul, Matrix.mul_apply]

theorem legacyMatEquiv_dag {N : ℕ} (A : Fin N → Fin N → ℂ) :
    legacyMatEquiv N (legacyMatDag A) = (legacyMatEquiv N A)ᴴ := by
  ext i j
  simp [legacyMatEquiv, legacyMatDag, Matrix.conjTranspose_apply]

theorem legacyMatEquiv_trace {N : ℕ} (A : Fin N → Fin N → ℂ) :
    legacyMatTrace A = Matrix.trace (legacyMatEquiv N A) := by
  rfl

/-- Bezpośredni most do istniejącego operatora `Hilbert_PauliQubit_Bridge.matAct2` (`MacierzC 2`). -/
theorem hilbert_matAct2_eq_mulVec (A : Fin 2 → Fin 2 → ℂ) (ψ : Fin 2 → ℂ) :
    matAct2 A ψ = legacyMatEquiv 2 A *ᵥ ψ := by
  funext i
  simp [matAct2, legacyMatEquiv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bezpośredni most: `Hilbert_PauliQubit_Bridge.pauliXMat` pokrywa się z kanonicznym `pauliMat 0`. -/
theorem hilbert_pauliXMat_eq_pauliMat0 :
    legacyMatEquiv 2 pauliXMat = pauliMat 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [legacyMatEquiv, pauliXMat, pauliMat]

/-- Bezpośredni most: macierz `Hilbert_PauliQubit_Bridge.unitaryQMat ω` w `Matrix (Fin 2) (Fin 2) ℂ`
realizuje dokładnie krok `L0_Seed.Q ω`. -/
theorem hilbert_unitaryQMat_mulVec_eq_Q (ω : ℝ) (u : SeedPair) :
    legacyMatEquiv 2 (unitaryQMat ω) *ᵥ seedPairEquivFin2 u = seedPairEquivFin2 (Q ω u) := by
  have hK : ∀ v : SeedPair, seedPairEquivFin2 v = pairToKet v := fun _ => rfl
  rw [hK, hK, ← hilbert_matAct2_eq_mulVec]
  funext i
  fin_cases i <;> simp [matAct2, unitaryQMat, pairToKet, Q]

#print axioms box240EquivSites_stepX
#print axioms box240EquivSites_stepY
#print axioms box240EquivSites_stepZ
#print axioms seedPairEquivFin2_isometry
#print axioms pauliMat_mulVec_eq_pauli
#print axioms diracSpinorEquivFin4_isometry
#print axioms weylSwap_intertwines_diracSymbol_and_tdm240
#print axioms weylToDiracBasis_isometry
#print axioms weylToDiracBasis_diracSymbol
#print axioms legacyMatEquiv_mul
#print axioms legacyMatEquiv_dag
#print axioms legacyMatEquiv_trace
#print axioms hilbert_matAct2_eq_mulVec
#print axioms hilbert_pauliXMat_eq_pauliMat0
#print axioms hilbert_unitaryQMat_mulVec_eq_Q

end SeedCore.L8_LegacyCompat

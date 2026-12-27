import SeedCore.V5.Optics.B5CFLModes
import SeedCore.V5.Optics.B5CFLMatrix
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
Pełny rozkład rzeczywistego kroku SEED na sumę prostą bloków.
Dwa ujęcia są użyteczne: dowolny pojedynczy mod można włożyć w przestrzeń
stanów, a dowolny stan można jednoznacznie rozłożyć w pełnej bazie modalnej.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L5_OpticalMaxwellLattice
open Matrix Polynomial

variable {n : Fin 3 → ℕ}

/-- Włożenie pary współczynników modu. -/
def insertMode (P : LinkArray n) : (Fin 2 → ℝ) →ₗ[ℝ] State n where
  toFun v := (v 0 • P, v 1 • P)
  map_add' v w := by simp [add_smul]
  map_smul' c v := by simp [mul_smul]

theorem insertMode_injective {P : LinkArray n} (hp : P ≠ 0) :
    Function.Injective (insertMode P) := by
  intro v w h
  have hf : v 0 • P = w 0 • P := congrArg Prod.fst h
  have hs : v 1 • P = w 1 • P := congrArg Prod.snd h
  funext a
  fin_cases a
  · exact smul_left_injective ℝ hp hf
  · exact smul_left_injective ℝ hp hs

namespace Medium

variable [∀ a, NeZero (n a)] (M : Medium n)

def yee (dt : ℝ) : Module.End ℝ (State n) :=
  let pos := LinearMap.fst ℝ (LinkArray n) (LinkArray n)
  let vel := LinearMap.snd ℝ (LinkArray n) (LinkArray n)
  let mid := pos - (dt / 2) • vel
  let next := vel + dt • M.K.comp mid
  (mid - (dt / 2) • next).prod next

/-- Zgodność definicyjna, bez przybliżeń i bez zmiany kolejności podpółkroków. -/
theorem yee_apply (dt : ℝ) (s : State n) :
    M.yee dt s = opticalYeeStep dt M.ne M.np s := rfl

theorem step_eq (dt : ℝ) (s : State n) :
    opticalYeeStep dt M.ne M.np s =
      (s.1 - (dt / 2) • s.2 - (dt / 2) • (s.2 + dt • M.K (s.1 - (dt / 2) • s.2)),
       s.2 + dt • M.K (s.1 - (dt / 2) • s.2)) := rfl

theorem step_insert (dt : ℝ) {P : LinkArray n} {μ : ℝ} (h : M.K P = μ • P)
    (v : Fin 2 → ℝ) :
    opticalYeeStep dt M.ne M.np (insertMode P v) =
      insertMode P (modalMatrix dt μ *ᵥ v) := by
  rw [step_eq]
  change (v 0 • P - (dt / 2) • v 1 • P -
    (dt / 2) • (v 1 • P + dt • M.K (v 0 • P - (dt / 2) • v 1 • P)),
    v 1 • P + dt • M.K (v 0 • P - (dt / 2) • v 1 • P)) = _
  simp only [map_sub, map_smul, h]
  apply Prod.ext <;> funext a x <;>
    simp [insertMode, modalMatrix, dotProduct, Fin.sum_univ_two] <;> ring

theorem iterate_insert (dt : ℝ) {P : LinkArray n} {μ : ℝ} (h : M.K P = μ • P)
    (v : Fin 2 → ℝ) (k : ℕ) :
    (opticalYeeStep dt M.ne M.np)^[k] (insertMode P v) =
      insertMode P ((modalMatrix dt μ ^ k) *ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, M.step_insert dt h, mulVec_mulVec, pow_succ']

/-- W każdej kolumnie współrzędnych znajdują się amplitudy A i E tego samego modu. -/
def coordinates : State n ≃ₗ[ℝ] (Fin 2 × ModeIndex n → ℝ) where
  toFun s p := ![M.coeff s.1, M.coeff s.2] p.1 p.2
  invFun v := (M.coeff.symm fun i => v (0, i), M.coeff.symm fun i => v (1, i))
  left_inv s := by
    change (M.coeff.symm (M.coeff s.1), M.coeff.symm (M.coeff s.2)) = _
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv v := by
    funext ⟨a, i⟩
    fin_cases a <;> simp
  map_add' s t := by
    funext ⟨a, i⟩
    fin_cases a <;> simp
  map_smul' c s := by
    funext ⟨a, i⟩
    fin_cases a <;> simp

theorem coordinates_first (s : State n) (i : ModeIndex n) :
    M.coordinates s (0, i) = M.coeff s.1 i := rfl

theorem coordinates_second (s : State n) (i : ModeIndex n) :
    M.coordinates s (1, i) = M.coeff s.2 i := rfl

theorem coordinates_step (dt : ℝ) (s : State n) :
    M.coordinates (opticalYeeStep dt M.ne M.np s) =
      blockDiagonal (fun i => modalMatrix dt (M.eigenvalue i)) *ᵥ M.coordinates s := by
  funext ⟨a, i⟩
  rw [mulVec_blocks, step_eq]
  fin_cases a <;>
    simp [modalMatrix, mulVec, dotProduct, Fin.sum_univ_two, coordinates_first,
      coordinates_second, coeff_K] <;> ring

/-- Sprzężenie całego operatora, ze wszystkimi modami jądra i obiema polaryzacjami. -/
theorem yee_block_decomposition (dt : ℝ) :
    M.coordinates.conj (M.yee dt) =
      Matrix.toLin' (blockDiagonal fun i => modalMatrix dt (M.eigenvalue i)) := by
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.conj_apply_apply, yee_apply, coordinates_step,
    LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]

theorem yee_charpoly (dt : ℝ) :
    (M.yee dt).charpoly = ∏ i : ModeIndex n,
      (X ^ 2 - C (2 - dt ^ 2 * M.eigenvalue i) * X + 1) := by
  rw [← M.coordinates.charpoly_conj, yee_block_decomposition, Matrix.charpoly_toLin',
    charpoly_blocks]
  simp only [modal_charpoly]

end Medium
end SeedCore.V5.B5CFL

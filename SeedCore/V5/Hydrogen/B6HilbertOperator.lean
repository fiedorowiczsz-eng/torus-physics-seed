import SeedCore.V5.Hydrogen.B6HilbertSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# B6.1. Operator Pauliego na sumie Hilberta

Konstrukcja z jednostajnego oszacowania bloków. Rzeczywista energia w każdym
bloku daje samosprzężoność. Gęstość sumy algebraicznej daje jednoznaczność.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels
open scoped ComplexConjugate

/-- Oszacowanie w normie sumy Hilberta z oszacowania na każdej powłoce. -/
theorem norm_le_of_block_le {x y : Hilbert} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ‖y k‖ ≤ C * ‖x k‖) : ‖y‖ ≤ C * ‖x‖ := by
  calc
    ‖y‖ ≤ ‖C • x‖ := lp.norm_mono (by simp) fun k => by
      change ‖y k‖ ≤ ‖C • x k‖
      rw [norm_smul, Real.norm_of_nonneg hC]
      exact h k
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hC]

/-- Podniesienie jednostajnie ograniczonej rodziny blokowej. -/
def blockOperator (T : ∀ k, Block k →ₗ[ℂ] Block k) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ k u, ‖T k u‖ ≤ C * ‖u‖) : Hilbert →L[ℂ] Hilbert := by
  have hm (x : Hilbert) : Memℓp (fun k => T k (x k)) 2 := by
    refine ((lp.memℓp x).const_smul C).mono' fun k => ?_
    change ‖T k (x k)‖ ≤ ‖C • x k‖
    rw [norm_smul, Real.norm_of_nonneg hC]
    exact hT k _
  let M : Hilbert →ₗ[ℂ] Hilbert :=
    { toFun := fun x => ⟨fun k => T k (x k), hm x⟩
      map_add' := fun x y => lp.ext (funext fun k => map_add (T k) (x k) (y k))
      map_smul' := fun c x => lp.ext (funext fun k => map_smul (T k) c (x k)) }
  exact M.mkContinuous C fun x => norm_le_of_block_le hC fun k => hT k (x k)

@[simp] theorem blockOperator_apply (T : ∀ k, Block k →ₗ[ℂ] Block k)
    (C : ℝ) (hC : 0 ≤ C) (hT : ∀ k u, ‖T k u‖ ≤ C * ‖u‖) (x : Hilbert) (k : ℕ) :
    blockOperator T C hC hT x k = T k (x k) := rfl

/-- Szczególny przypadek mnożnika skalarnego. -/
def multiplier (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ k, ‖d k‖ ≤ C) :
    Hilbert →L[ℂ] Hilbert :=
  blockOperator (fun k => d k • (LinearMap.id : Block k →ₗ[ℂ] Block k)) C hC
    (fun k u => by
      rw [LinearMap.smul_apply, LinearMap.id_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _))

@[simp] theorem multiplier_apply (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ k, ‖d k‖ ≤ C) (x : Hilbert) (k : ℕ) :
    multiplier d C hC hd x k = d k • x k := rfl

theorem norm_energy (e : ℝ) (k : ℕ) :
    ‖(energy e k : ℂ)‖ = |e| / ((k : ℝ) + 1)^2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, energy, abs_div, abs_neg, abs_of_nonneg (sq_nonneg ((k : ℝ) + 1))]

theorem norm_energy_antitone (e : ℝ) : Antitone fun k => ‖(energy e k : ℂ)‖ := by
  intro i j hij
  simp only [norm_energy]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1) _)

theorem norm_energy_le (e : ℝ) (k : ℕ) : ‖(energy e k : ℂ)‖ ≤ |e| := by
  simpa only [norm_energy, Nat.cast_zero, zero_add, one_pow, div_one] using
    norm_energy_antitone e (Nat.zero_le k)

/-- Hamiltonian Pauliego na całej przestrzeni stanów związanych. -/
def pauliH_hilbert (e : ℝ) : Hilbert →L[ℂ] Hilbert :=
  multiplier (fun k => (energy e k : ℂ)) |e| (abs_nonneg _) (norm_energy_le e)

@[simp] theorem pauliH_hilbert_apply (e : ℝ) (x : Hilbert) (k : ℕ) :
    pauliH_hilbert e x k = (energy e k : ℂ) • x k := rfl

theorem pauliH_hilbert_single (e : ℝ) (k : ℕ) (u : Block k) :
    pauliH_hilbert e (lp.single (E := Block) 2 k u) =
      (energy e k : ℂ) • lp.single (E := Block) 2 k u := by
  refine lp.ext (funext fun j => ?_)
  rw [pauliH_hilbert_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hj : j = k
  · subst j
    rfl
  rw [lp.single_apply_ne _ _ _ hj, smul_zero, smul_zero]

/-- Zgodność z oryginalnym operatorem na sumie algebraicznej. -/
theorem pauliH_hilbert_includeBound (e : ℝ) (v : BoundSpace) :
    pauliH_hilbert e (includeBound v) = includeBound (pauliH e v) := by
  refine lp.ext (funext fun k => ?_)
  rw [pauliH_hilbert_apply, includeBound_apply, includeBound_apply, pauliH, diagonal_apply,
    map_smul]

theorem pauliH_hilbert_unique (e : ℝ) (T : Hilbert →L[ℂ] Hilbert)
    (h : ∀ v, T (includeBound v) = includeBound (pauliH e v)) :
    T = pauliH_hilbert e := by
  have heq : ⇑T = ⇑(pauliH_hilbert e) :=
    includeBound_denseRange.equalizer T.continuous (pauliH_hilbert e).continuous
      (funext fun v => (h v).trans (pauliH_hilbert_includeBound e v).symm)
  exact ContinuousLinearMap.ext (congrFun heq)

/-- W każdym składniku sumy sprzężenie pozostawia energię bez zmian. -/
theorem pauliH_hilbert_selfAdjoint (e : ℝ) : IsSelfAdjoint (pauliH_hilbert e) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (pauliH_hilbert e x) y = inner ℂ x (pauliH_hilbert e y)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [pauliH_hilbert_apply, pauliH_hilbert_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- Działanie na jednym bloku daje dolne ograniczenie normy operatorowej. -/
theorem norm_ge_of_single (T : Hilbert →L[ℂ] Hilbert) (k : ℕ) (z : ℂ)
    (h : ∀ u : Block k, T (lp.single (E := Block) 2 k u) =
      z • lp.single (E := Block) 2 k u) : ‖z‖ ≤ ‖T‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Block k)
  have hb := T.le_opNorm (lp.single (E := Block) 2 k u)
  rw [h, norm_smul] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr (single_ne_zero hu))

theorem pauliH_hilbert_norm (e : ℝ) : ‖pauliH_hilbert e‖ = |e| := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg e) fun x =>
      norm_le_of_block_le (abs_nonneg e) fun k => ?_
    rw [pauliH_hilbert_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_energy_le e k) (norm_nonneg _)
  · simpa only [norm_energy, Nat.cast_zero, zero_add, one_pow, div_one] using
      norm_ge_of_single (pauliH_hilbert e) 0 (energy e 0 : ℂ) (pauliH_hilbert_single e 0)

end SeedCore.V5.B6Hilbert
end

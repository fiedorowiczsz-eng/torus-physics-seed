import SeedCore.V5.Hydrogen.B6HilbertContinuous
import SeedCore.L5_HydrogenOperator
import Mathlib.Analysis.PSeries

/-!
# B6.1. Relacja Coulomba na gęstej sumie algebraicznej

Przenosimy relację operatorową z SEED. Ograniczony Hamiltonian jest przez nią
jednoznacznie wyznaczony, mimo że drugi czynnik, operator `principal`, nie ma
ograniczonego przedłużenia. Podajemy dokładny warunek przynależności do obrazu H.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels SeedCore.L5_HydrogenOperator
open SeedCore.L5_CoulombCasimir

theorem principal_surjective : Function.Surjective principal := by
  intro v
  refine ⟨diagonal (fun k => (((k : ℂ) + 1)^2)⁻¹) v, ?_⟩
  exact DFunLike.congr_fun principal_inverse v

theorem pauliH_hilbert_principal (e : ℝ) (v : BoundSpace) :
    pauliH_hilbert e (includeBound (principal v)) = -(e : ℂ) • includeBound v := by
  have hh : pauliH e (principal v) = -(e : ℂ) • v := DFunLike.congr_fun (hamiltonian_relation e) v
  rw [pauliH_hilbert_includeBound, hh, map_smul]

/-- Żadne założenie o postaci blokowej, samosprzężoności ani widmie T. -/
theorem hamiltonian_hilbert_iff (e : ℝ) (T : Hilbert →L[ℂ] Hilbert) :
    (∀ v, T (includeBound (principal v)) = -(e : ℂ) • includeBound v) ↔
      T = pauliH_hilbert e := by
  constructor
  · intro h
    apply pauliH_hilbert_unique
    intro w
    obtain ⟨v, rfl⟩ := principal_surjective w
    rw [← pauliH_hilbert_includeBound, h, pauliH_hilbert_principal]
  · rintro rfl
    exact pauliH_hilbert_principal e

/-- Symetria infinitezymalna zachodzi na wspólnej dziedzinie algebraicznej. -/
theorem pauliH_hilbert_action_core (e : ℝ) (X : SeedCore.L5_SO4Lie.so4) (v : BoundSpace) :
    pauliH_hilbert e (includeBound (action X v)) = includeBound (action X (pauliH e v)) := by
  rw [pauliH_hilbert_includeBound]
  exact congrArg includeBound (DFunLike.congr_fun (symmetry e X).eq v)

theorem principal_weight_energy (e : ℝ) (k : ℕ) :
    ((k : ℂ) + 1)^2 * (energy e k : ℂ) = -(e : ℂ) := by
  rw [mul_comm]
  have h : energy e k * ((k : ℝ) + 1)^2 = -e := div_mul_cancel₀ _ (by positivity)
  exact_mod_cast h

/-- Obraz H jest dziedziną maksymalnego mnożnika przez n². -/
theorem pauliH_hilbert_mem_range_iff {e : ℝ} (he : 0 < e) (x : Hilbert) :
    x ∈ Set.range (pauliH_hilbert e) ↔
      Memℓp (fun k : ℕ => ((k : ℂ) + 1)^2 • x k) 2 := by
  constructor
  · rintro ⟨y, rfl⟩
    have h : (fun k : ℕ => ((k : ℂ) + 1)^2 • pauliH_hilbert e y k) =
        -(e : ℂ) • (y : ∀ k, Block k) := by
      funext k
      rw [pauliH_hilbert_apply, smul_smul, principal_weight_energy]
      rfl
    rw [h]
    exact (lp.memℓp y).const_smul _
  · intro h
    let y : Hilbert := ⟨fun k : ℕ => ((k : ℂ) + 1)^2 • x k, h⟩
    have he' : -(e : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr he.ne')
    refine ⟨(-(e : ℂ))⁻¹ • y, ?_⟩
    rw [map_smul]
    refine lp.ext (funext fun k => ?_)
    change (-(e : ℂ))⁻¹ • ((energy e k : ℂ) • (((k : ℂ) + 1)^2 • x k)) = x k
    rw [smul_smul (energy e k : ℂ), mul_comm, principal_weight_energy, inv_smul_smul₀ he']

/-- Próba przeniesienia całego iloczynu na operatory ograniczone wymusiłaby
surjektywność H przy skali 1. -/
theorem principal_no_bounded_extension :
    ¬ ∃ C : Hilbert →L[ℂ] Hilbert, ∀ v, C (includeBound v) = includeBound (principal v) := by
  rintro ⟨C, hC⟩
  have hh : (fun x => pauliH_hilbert 1 (C x)) = (fun x : Hilbert => -x) := by
    refine includeBound_denseRange.equalizer
      ((pauliH_hilbert 1).continuous.comp C.continuous) continuous_id.neg ?_
    funext v
    change pauliH_hilbert 1 (C (includeBound v)) = -includeBound v
    rw [hC, pauliH_hilbert_principal, Complex.ofReal_one, neg_one_smul]
  apply pauliH_hilbert_not_surjective (by norm_num : (0 : ℝ) < 1)
  exact fun y => ⟨C (-y), (congrFun hh (-y)).trans (neg_neg y)⟩

/-- W obrazie algebraicznej inkluzji są dokładnie stany o skończonym nośniku blokowym. -/
theorem mem_range_includeBound_iff (x : Hilbert) :
    x ∈ Set.range includeBound ↔ {k | x k ≠ 0}.Finite := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (DFinsupp.finite_support v).subset fun k hk hz =>
      hk (by rw [includeBound_apply, hz, map_zero])
  · intro h
    let u : BoundSpace := DFinsupp.mk h.toFinset (fun i => (blockChart i).symm (x i))
    refine ⟨u, lp.ext (funext fun k => ?_)⟩
    rw [includeBound_apply]
    by_cases hk : k ∈ h.toFinset
    · have hku : u k = (blockChart k).symm (x k) := DFinsupp.mk_of_mem hk
      rw [hku, LinearEquiv.apply_symm_apply]
    · have hku : u k = 0 := DFinsupp.mk_of_notMem hk
      have hkx : x k = 0 := by
        by_contra hn
        exact hk (h.mem_toFinset.mpr hn)
      rw [hku, map_zero, hkx]

/-- Przykład nieskończonego ogona. W każdej powłoce występuje jedna amplituda −1/n². -/
def tailComponent (k : ℕ) : Block k :=
  (energy 1 k : ℂ) • EuclideanSpace.single (0, 0) 1

theorem tailComponent_norm (k : ℕ) :
    ‖tailComponent k‖ = 1 / ((k : ℝ) + 1)^2 := by
  rw [tailComponent, norm_smul, norm_energy, abs_one,
    EuclideanSpace.orthonormal_single.norm_eq_one, mul_one]

theorem tailComponent_memℓp : Memℓp tailComponent 2 := by
  refine memℓp_gen ?_
  norm_cast
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^4) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine (hs.comp_injective Nat.succ_injective).congr fun k => ?_
  simp only [Function.comp_apply, Nat.cast_succ, tailComponent_norm, div_pow, one_pow, ← pow_mul]

def tailState : Hilbert := ⟨tailComponent, tailComponent_memℓp⟩

theorem tailState_weight_norm (k : ℕ) : ‖((k : ℂ) + 1)^2 • tailState k‖ = 1 := by
  change ‖((k : ℂ) + 1)^2 • tailComponent k‖ = 1
  rw [tailComponent, smul_smul, principal_weight_energy, Complex.ofReal_one, neg_one_smul,
    norm_neg]
  exact EuclideanSpace.orthonormal_single.norm_eq_one _

/-- Jawny świadek braku surjektywności. Kandydat na preobraz miałby stałe,
dodatnie normy bloków, co przeczy sumowalności kwadratów. -/
theorem tailState_not_in_range {e : ℝ} (he : 0 < e) :
    tailState ∉ Set.range (pauliH_hilbert e) := by
  rw [pauliH_hilbert_mem_range_iff he]
  intro hm
  have hs : Summable (fun _ : ℕ => (1 : ℝ)) := by
    simpa only [tailState_weight_norm, Real.one_rpow] using hm.summable (by simp)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

theorem tailState_not_algebraic : tailState ∉ Set.range includeBound := by
  rintro ⟨v, hv⟩
  exact tailState_not_in_range (by norm_num : (0 : ℝ) < 1)
    (hv ▸ includeBound_mem_range (by norm_num : (0 : ℝ) < 1) v)

theorem includeBound_not_surjective : ¬ Function.Surjective includeBound :=
  fun h => tailState_not_algebraic (h tailState)

end SeedCore.V5.B6Hilbert
end

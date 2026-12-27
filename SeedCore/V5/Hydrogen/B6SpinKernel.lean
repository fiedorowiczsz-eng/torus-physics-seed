import SeedCore.V5.Hydrogen.B6SpinGroup

/-!
# Jądra reprezentacji i parzystość

Już powłoka k = 1 rozróżnia elementy pary z dokładnością do wspólnego
znaku. Na dodatnich parzystych k oba znaki znikają niezależnie.
-/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin SeedCore.L5_HydrogenLevels
open scoped Kronecker

/-- Jedynymi macierzami skalarnymi w SU(2) są oba znaki. -/
theorem su_scalar_cases (g : SU2) (z : ℂ) (h : g.val = z • (1 : Spin 1)) :
    g = 1 ∨ g = centralNeg := by
  have hd : g.val.det = 1 := g.property.2
  rw [h, det_smul, det_one, mul_one, Fintype.card_fin] at hd
  rcases sq_eq_one_iff.mp hd with rfl | rfl
  · rw [one_smul] at h
    exact Or.inl (Subtype.ext h)
  · rw [neg_one_smul] at h
    exact Or.inr (Subtype.ext h)

/-- Dla k > 0 skalarne działanie na spinie wymusza skalarną macierz spinora.
Wystarczają obie osie oraz kierunek (1,1). -/
theorem spinRep_scalar_cases (k : ℕ) (hk : 0 < k) (g : SU2) {z : ℂ} (hz : z ≠ 0)
    (h : (spinRep k g).val = z • (1 : Spin k)) :
    g = 1 ∨ g = centralNeg := by
  have act (v : Fin 2 → ℂ) : coherent k (g.val *ᵥ v) = z • coherent k v := by
    rw [← symPower_coherent, ← spinRep_val, h, Matrix.smul_mulVec, one_mulVec]
  have h₀₁ : g.val 0 1 = 0 := by
    have e : g.val 0 1 ^ k = 0 := by
      simpa [coherent, binomNorm, mulVec, dotProduct, Fin.sum_univ_two, zero_pow hk.ne']
        using congrFun (act ![0,1]) 0
    exact eq_zero_of_pow_eq_zero e
  have h₁₀ : g.val 1 0 = 0 := by
    have e : g.val 1 0 ^ k = 0 := by
      simpa [coherent, binomNorm, mulVec, dotProduct, Fin.sum_univ_two, zero_pow hk.ne']
        using congrFun (act ![1,0]) (Fin.last k)
    exact eq_zero_of_pow_eq_zero e
  have h₀₀ : g.val 0 0 ^ k = z := by
    simpa [coherent, binomNorm, mulVec, dotProduct, Fin.sum_univ_two]
      using congrFun (act ![1,0]) 0
  have hn : g.val 0 0 ≠ 0 := by
    intro e
    rw [e, zero_pow hk.ne'] at h₀₀
    exact hz h₀₀.symm
  let r : Fin (k+1) := ⟨1,by omega⟩
  have h₁₁ : g.val 1 1 = g.val 0 0 := by
    have hr : r.val = 1 := rfl
    have e : binomNorm k r * g.val 0 0 ^ (k-1) * g.val 1 1 = z * binomNorm k r := by
      simpa [coherent, hr, mulVec, dotProduct, Fin.sum_univ_two, h₀₁, h₁₀]
        using congrFun (act ![1,1]) r
    apply mul_left_cancel₀ (mul_ne_zero (binomNorm_ne_zero k r) (pow_ne_zero (k-1) hn))
    rw [e, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk, h₀₀, mul_comm]
  apply su_scalar_cases g (g.val 0 0)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, h₀₁, h₁₀, h₁₁]

/-- Gdy iloczyn Kroneckera jest tożsamością, oba czynniki są skalarne. -/
theorem kronecker_eq_one_scalars (k : ℕ) (M N : Spin k)
    (h : M ⊗ₖ N = (1 : Matrix (PairIndex k) (PairIndex k) ℂ)) :
    M 0 0 ≠ 0 ∧ N 0 0 ≠ 0 ∧ M = M 0 0 • (1 : Spin k) ∧ N = N 0 0 • (1 : Spin k) := by
  have hd : M 0 0 * N 0 0 = 1 := by
    change (M ⊗ₖ N) (0,0) (0,0) = 1
    rw [h, Matrix.one_apply_eq]
  have hm : M 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  have hn : N 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one hd
  refine ⟨hm, hn, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    apply mul_right_cancel₀ hn
    have he : M i j * N 0 0 = (1 : Spin k) i j := by
      change (M ⊗ₖ N) (i,0) (j,0) = _
      rw [h]
      simp [Matrix.one_apply]
    rw [he, Matrix.smul_apply, smul_eq_mul, mul_right_comm (M 0 0), hd, one_mul]
  · apply Matrix.ext
    intro i j
    apply mul_left_cancel₀ hm
    have he : M 0 0 * N i j = (1 : Spin k) i j := by
      change (M ⊗ₖ N) (0,i) (0,j) = _
      rw [h]
      simp [Matrix.one_apply]
    rw [he, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hd, one_mul]

theorem sign_eq_one_iff {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : ℕ) (U : unitaryGroup ι ℂ) (h : U.val = (-1 : ℂ)^k • (1 : Matrix ι ι ℂ)) :
    U = 1 ↔ Even k := by
  rw [Subtype.ext_iff, h, ← neg_one_pow_eq_one_iff_even (show (-1 : ℂ) ≠ 1 by norm_num)]
  change (-1 : ℂ)^k • (1 : Matrix ι ι ℂ) = 1 ↔ (-1 : ℂ)^k = 1
  constructor
  · intro he
    exact (smul_left_injective (R := ℂ) (one_ne_zero : (1 : Matrix ι ι ℂ) ≠ 0))
      (he.trans (one_smul _ _).symm)
  · intro he
    rw [he, one_smul]

theorem spinRep_ker_iff (k : ℕ) (hk : 0 < k) (g : SU2) :
    spinRep k g = 1 ↔ g = 1 ∨ Even k ∧ g = centralNeg := by
  have hc := sign_eq_one_iff k _ (spinRep_center k)
  constructor
  · intro h
    have hm : (spinRep k g).val = (1 : ℂ) • (1 : Spin k) := by rw [h, one_smul]; rfl
    rcases spinRep_scalar_cases k hk g one_ne_zero hm with h₁ | rfl
    · exact Or.inl h₁
    · exact Or.inr ⟨hc.mp h, rfl⟩
  · rintro (rfl | ⟨he,rfl⟩)
    · exact map_one _
    · exact hc.mpr he

/-- Pełne jądro na każdej dodatniej powłoce, z obiema możliwościami parzystości. -/
theorem pairRep_ker_iff (k : ℕ) (hk : 0 < k) (p : SU2 × SU2) :
    pairRep k p = 1 ↔ p = 1 ∨ p = (centralNeg, centralNeg) ∨
      Even k ∧ (p = (centralNeg, 1) ∨ p = (1, centralNeg)) := by
  have hl := sign_eq_one_iff k _ (pairRep_center_left k)
  have hr := sign_eq_one_iff k _ (pairRep_center_right k)
  constructor
  · obtain ⟨g,f⟩ := p
    intro h
    have hx : (spinRep k g).val ⊗ₖ (spinRep k f).val =
        (1 : Matrix (PairIndex k) (PairIndex k) ℂ) := congrArg Subtype.val h
    obtain ⟨hg,hf,mg,mf⟩ := kronecker_eq_one_scalars k _ _ hx
    rcases spinRep_scalar_cases k hk g hg mg with rfl | rfl <;>
      rcases spinRep_scalar_cases k hk f hf mf with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hr.mp h, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨hl.mp h, Or.inl rfl⟩)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨he, rfl | rfl⟩)
    · exact map_one _
    · exact pairRep_center k
    · exact hl.mpr he
    · exact hr.mpr he

theorem pairRep_fundamental_ker_iff (p : SU2 × SU2) :
    pairRep 1 p = 1 ↔ p = 1 ∨ p = (centralNeg, centralNeg) := by
  simpa using pairRep_ker_iff 1 (by decide) p

/-- Poziom n = 2 wystarcza do wykrycia całego wspólnego jądra. -/
theorem pairRep_all_ker_iff (p : SU2 × SU2) :
    (∀ k, pairRep k p = 1) ↔ p = 1 ∨ p = (centralNeg, centralNeg) := by
  constructor
  · intro h
    exact (pairRep_fundamental_ker_iff p).mp (h 1)
  · rintro (rfl | rfl) k
    · exact map_one _
    · exact pairRep_center k

/-- Zgodność wszystkich bloków jest równoważna równości podniesień
z dokładnością do wspólnego znaku. -/
theorem pairRep_all_eq_iff (p q : SU2 × SU2) :
    (∀ k, pairRep k p = pairRep k q) ↔ p = q ∨ p = (centralNeg, centralNeg) * q := by
  have he : (∀ k, pairRep k p = pairRep k q) ↔ ∀ k, pairRep k (p * q⁻¹) = 1 := by
    simp only [map_mul, map_inv, mul_inv_eq_one]
  rw [he, pairRep_all_ker_iff, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

end SeedCore.V5.B6Spin
end

import SeedCore.V5.Hydrogen.B6SpinPower
import SeedCore.L5_HydrogenLevels
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Dwie chiralności na poziomie n = k + 1 -/

set_option autoImplicit false

noncomputable section
namespace SeedCore.V5.B6Spin

open Matrix SeedCore.L5_SO4Spin SeedCore.L5_HydrogenLevels
open scoped Kronecker

/-- Iloczyn tensorowy dwóch spinów o tej samej najwyższej wadze. -/
def pairRep (k : ℕ) : (SU2 × SU2) →* ↥(unitaryGroup (PairIndex k) ℂ) where
  toFun p := ⟨(spinRep k p.1).val ⊗ₖ (spinRep k p.2).val,
    kronecker_mem_unitary (spinRep k p.1).property (spinRep k p.2).property⟩
  map_one' := by
    apply Subtype.ext
    change (spinRep k 1).val ⊗ₖ (spinRep k 1).val = (1 : Matrix (PairIndex k) (PairIndex k) ℂ)
    rw [map_one]
    exact one_kronecker_one
  map_mul' p q := by
    apply Subtype.ext
    change (spinRep k (p.1 * q.1)).val ⊗ₖ (spinRep k (p.2 * q.2)).val =
      (spinRep k p.1).val ⊗ₖ (spinRep k p.2).val * (spinRep k q.1).val ⊗ₖ (spinRep k q.2).val
    rw [map_mul, map_mul, ← mul_kronecker_mul]
    rfl

theorem pairRep_val (k : ℕ) (p : SU2 × SU2) :
    (pairRep k p).val = (spinRep k p.1).val ⊗ₖ (spinRep k p.2).val := rfl

theorem continuous_pairRep (k : ℕ) : Continuous (pairRep k) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hc := continuous_subtypeVal.comp (continuous_spinRep k)
  exact ((hc.comp continuous_fst).matrix_elem i.1 j.1).mul
    ((hc.comp continuous_snd).matrix_elem i.2 j.2)

theorem pairRep_ground (p : SU2 × SU2) : pairRep 0 p = 1 := by
  apply Subtype.ext
  rw [pairRep_val, spinRep_ground, spinRep_ground]
  exact one_kronecker_one

/-- Każdy z dwóch znaków pojedynczo działa parzystością k. -/
theorem pairRep_center_left (k : ℕ) :
    (pairRep k (centralNeg, 1)).val =
      (-1 : ℂ)^k • (1 : Matrix (PairIndex k) (PairIndex k) ℂ) := by
  rw [pairRep_val, spinRep_center, map_one, smul_kronecker]
  exact congrArg (fun M => (-1 : ℂ)^k • M) one_kronecker_one

theorem pairRep_center_right (k : ℕ) :
    (pairRep k (1, centralNeg)).val =
      (-1 : ℂ)^k • (1 : Matrix (PairIndex k) (PairIndex k) ℂ) := by
  rw [pairRep_val, spinRep_center, map_one, kronecker_smul]
  exact congrArg (fun M => (-1 : ℂ)^k • M) one_kronecker_one

/-- Oba znaki łącznie działają trywialnie na każdej powłoce. -/
theorem pairRep_center (k : ℕ) : pairRep k (centralNeg, centralNeg) = 1 := by
  apply Subtype.ext
  rw [pairRep_val, spinRep_center, smul_kronecker, kronecker_smul, smul_smul, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_smul, one_kronecker_one]
  rfl

/-- Niezależność od wyboru jednego z dwóch przeciwnych podniesień. -/
theorem pairRep_neg_neg (k : ℕ) (g h : SU2) :
    pairRep k (centralNeg * g, centralNeg * h) = pairRep k (g, h) := by
  change pairRep k ((centralNeg, centralNeg) * (g, h)) = _
  rw [map_mul, pairRep_center, one_mul]

theorem pairRep_of_neg (k : ℕ) {p q : SU2 × SU2}
    (h₁ : p.1.val = -q.1.val) (h₂ : p.2.val = -q.2.val) :
    pairRep k p = pairRep k q := by
  have ha : p.1 = centralNeg * q.1 := Subtype.ext (h₁.trans (centralNeg_mul _).symm)
  have hb : p.2 = centralNeg * q.2 := Subtype.ext (h₂.trans (centralNeg_mul _).symm)
  exact (congrArg (pairRep k) (Prod.ext ha hb)).trans (pairRep_neg_neg k q.1 q.2)

end SeedCore.V5.B6Spin
end

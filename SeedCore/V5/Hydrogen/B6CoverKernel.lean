import SeedCore.V5.Hydrogen.B6CoverAction
import Mathlib.Data.Set.Card

/-!
# Jądro pokrycia

Podstawienie q = 1 wymusza równość czynników. Element wspólny musi
komutować z I i J, więc wszystkie trzy składowe urojone znikają.
Warunek jednostkowej normy daje dokładnie dwa znaki.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B6Cover

open Matrix
open scoped Quaternion

theorem cover_eq_one_iff_action (g : Spin4) :
    cover g = 1 ↔ ∀ q : ℍ, (toQuat g.1).val * q * star (toQuat g.2).val = q := by
  constructor
  · intro h q
    apply coords.injective
    rw [← cover_mulVec, h]
    exact Matrix.one_mulVec _
  · intro h
    apply Subtype.ext
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨q, rfl⟩ := coords.surjective x
    rw [cover_mulVec, h]
    exact (Matrix.one_mulVec _).symm

theorem unitQuat_mul_star_iff (u v : UnitQuat) (q : ℍ) :
    u.val * q * star v.val = q ↔ u.val * q = q * v.val := by
  constructor
  · intro h
    have e := congrArg (· * v.val) h
    simpa only [mul_assoc, v.property.1, mul_one] using e
  · intro h
    rw [h, mul_assoc, v.property.2, mul_one]

theorem central_quaternion_real (u : ℍ) (h : ∀ q : ℍ, u * q = q * u) :
    u = (u.re : ℍ) := by
  have hi := h ⟨0, 1, 0, 0⟩
  have hj := h ⟨0, 0, 1, 0⟩
  have hx := congrArg QuaternionAlgebra.imK hj
  have hy := congrArg QuaternionAlgebra.imK hi
  have hz := congrArg QuaternionAlgebra.imJ hi
  simp at hx hy hz
  ext
  · rfl
  · simp only [Quaternion.imI_coe]; linarith
  · simp only [Quaternion.imJ_coe]; linarith
  · simp only [Quaternion.imK_coe]; linarith

theorem central_unitQuat (u : UnitQuat) (h : ∀ q : ℍ, u.val * q = q * u.val) :
    u.val = 1 ∨ u.val = -1 := by
  have hr := central_quaternion_real u.val h
  have he : u.val.re ^ 2 = 1 := by
    rw [← Quaternion.normSq_coe, ← hr, unitQuat_normSq]
  rcases sq_eq_one_iff.mp he with h₁ | h₂
  · left
    exact hr.trans (by rw [h₁, Quaternion.coe_one])
  · right
    exact hr.trans (by rw [h₂, Quaternion.coe_neg, Quaternion.coe_one])

theorem toQuat_val_injective : Function.Injective (fun A : SU2 => (toQuat A).val) :=
  fun _ _ h => toQuat.injective (Subtype.ext h)

@[simp] theorem cover_minusOne : cover minusOne = 1 := by
  rw [cover_eq_one_iff_action]
  intro q
  change (toQuat negId).val * q * star (toQuat negId).val = q
  rw [toQuat_negId, star_neg, star_one, neg_mul, neg_mul_neg, one_mul, mul_one]

theorem cover_eq_one_iff (g : Spin4) :
    cover g = 1 ↔ g = 1 ∨ g = minusOne := by
  constructor
  · intro h
    have hq := (cover_eq_one_iff_action g).mp h
    simp only [unitQuat_mul_star_iff] at hq
    have huv : g.1 = g.2 := toQuat_val_injective (by simpa only [mul_one, one_mul] using hq 1)
    rw [← huv] at hq
    rcases central_unitQuat (toQuat g.1) hq with h₁ | h₂
    · have ha : g.1 = 1 := toQuat_val_injective (by
        change (toQuat g.1).val = (toQuat 1).val
        rw [map_one]
        exact h₁)
      exact Or.inl (Prod.ext ha (huv.symm.trans ha))
    · have ha : g.1 = negId := toQuat_val_injective (h₂.trans toQuat_negId.symm)
      exact Or.inr (Prod.ext ha (huv.symm.trans ha))
  · rintro (rfl | rfl)
    · exact map_one cover
    · exact cover_minusOne

theorem ker_cover : (cover.ker : Set Spin4) = {1, minusOne} := by
  ext g
  exact cover_eq_one_iff g

theorem card_ker_cover : Nat.card cover.ker = 2 := by
  change (cover.ker : Set Spin4).ncard = 2
  rw [ker_cover]
  exact Set.ncard_pair minusOne_ne_one.symm

theorem cover_eq_cover_iff (g h : Spin4) :
    cover g = cover h ↔ g = h ∨ g = minusOne * h := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, cover_eq_one_iff, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]

theorem fiber_cover (g : Spin4) :
    cover ⁻¹' {cover g} = {g, minusOne * g} := by
  ext h
  exact cover_eq_cover_iff h g

end SeedCore.V5.B6Cover

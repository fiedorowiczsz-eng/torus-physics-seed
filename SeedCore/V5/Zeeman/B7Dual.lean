import SeedCore.V5.Zeeman.B7Analytic

set_option autoImplicit false
noncomputable section

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open Filter Topology
open scoped InnerProductSpace ContDiff

namespace SeedCore.V5.B7Envelope
open B7Rel B7Wilson B7Applied
variable {n : Fin 3 → ℕ}

def total (J : LinkArray n) : ℝ := ∑ a, ∑ x, |J a x|

theorem total_nonneg (J : LinkArray n) : 0 ≤ total J :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem dual_bound {D : LinkArray n} (hd : ‖D‖ ≤ 1) (J : LinkArray n) :
    |linkSum D J| ≤ total J := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have ha := ((norm_le_pi_norm (D a) x).trans (norm_le_pi_norm D a)).trans hd
  rw [Real.norm_eq_abs] at ha
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem realizes (J : LinkArray n) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ D : LinkArray n, ‖D‖ ≤ 1 ∧ linkSum D J = t * total J := by
  let D : LinkArray n := fun i x => if 0 ≤ J i x then t else -t
  refine ⟨D,(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_,?_⟩
  · rw [Real.norm_eq_abs]
    unfold D
    split
    · exact ht
    · rwa [abs_neg]
  · unfold linkSum total
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    unfold D
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (not_le.mp h),neg_mul,mul_neg]

theorem interval {J : LinkArray n} {a s : ℝ} :
    (∃ D : LinkArray n, ‖D‖ ≤ 1 ∧ a * linkSum D J = s) ↔ |s| ≤ |a| * total J := by
  constructor
  · rintro ⟨D,hd,rfl⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (dual_bound hd _) (abs_nonneg _)
  · intro hs
    have hu := total_nonneg J
    have ha : |a * total J| = |a| * total J := by rw [abs_mul,abs_of_nonneg hu]
    rw [← ha] at hs
    by_cases hz : a * total J = 0
    · rw [hz,abs_zero,abs_nonpos_iff] at hs
      exact ⟨0,by simp,by simp [linkSum,hs]⟩
    obtain ⟨D,hd,he⟩ := realizes J (t := s / (a * total J)) (by
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hz),one_mul]
      exact hs)
    refine ⟨D,hd,?_⟩
    rw [he,mul_left_comm,div_mul_cancel₀ _ hz]

end SeedCore.V5.B7Envelope

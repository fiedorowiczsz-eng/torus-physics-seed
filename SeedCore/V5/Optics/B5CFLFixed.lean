import SeedCore.V5.Optics.B5CFLPhysical

/-!
Mnożnik +1. Po przejściu do obserwabli znikają łańcuchy Jordana
odpowiedzialne za dryf. Pozostaje stałe pole elektryczne o zerowym
strumieniu przez każdą plakietkę.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

namespace Medium

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open scoped RealInnerProductSpace

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

theorem measured_zero_iff (s : State n) :
    M.measured s = 0 ↔ s.2 = 0 ∧ M.K s.1 = 0 := by
  rw [← M.observe_zero_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem physical_difference (dt : ℝ) (s : State n) :
    (M.physicalStep dt - 1) (M.measured s) = M.measured (M.yee dt s - s) := by
  rw [LinearMap.sub_apply, one_apply_eq_self, physical_step, yee_apply]
  exact (map_sub M.observe.rangeRestrict _ _).symm

theorem yee_fixed_iff {dt : ℝ} (hd : dt ≠ 0) (s : State n) :
    M.yee dt s = s ↔ M.observe s = 0 := by
  refine ⟨fun h => ?_, M.invisible_fixed dt⟩
  have he := congrArg Prod.snd h
  have ha := congrArg Prod.fst h
  rw [yee_apply, step_eq] at he ha
  change s.2 + dt • M.K (s.1 - (dt / 2) • s.2) = s.2 at he
  change s.1 - (dt / 2) • s.2 -
    (dt / 2) • (s.2 + dt • M.K (s.1 - (dt / 2) • s.2)) = s.1 at ha
  rw [he, sub_sub, ← add_smul, add_halves, sub_eq_self] at ha
  have hz := (smul_eq_zero_iff_right hd).mp ha
  rw [hz, smul_zero, sub_zero, zero_add] at he
  exact (M.observe_zero_iff s).mpr ⟨hz, (smul_eq_zero_iff_right hd).mp he⟩

theorem physical_fixed_iff {dt : ℝ} (hd : dt ≠ 0) (s : State n) :
    M.physicalStep dt (M.measured s) = M.measured s ↔ M.K s.1 = 0 ∧ M.K s.2 = 0 := by
  rw [← sub_eq_zero]
  change (M.physicalStep dt - 1) (M.measured s) = 0 ↔ _
  rw [physical_difference, measured_zero_iff, Prod.snd_sub, Prod.fst_sub, sub_eq_zero,
    yee_apply, step_eq]
  constructor
  · rintro ⟨he, ha⟩
    change s.2 + dt • M.K (s.1 - (dt / 2) • s.2) = s.2 at he
    change M.K (s.1 - (dt / 2) • s.2 -
      (dt / 2) • (s.2 + dt • M.K (s.1 - (dt / 2) • s.2)) - s.1) = 0 at ha
    rw [he, sub_sub s.1 ((dt / 2) • s.2) ((dt / 2) • s.2), ← add_smul, add_halves,
      sub_right_comm, sub_self, zero_sub,
      map_neg, map_smul, neg_eq_zero] at ha
    have hz := (smul_eq_zero_iff_right hd).mp ha
    rw [map_sub, map_smul, hz, smul_zero, sub_zero, add_eq_left] at he
    exact ⟨(smul_eq_zero_iff_right hd).mp he, hz⟩
  · rintro ⟨ha, he⟩
    simp [ha, he]

theorem K_sq_zero {A : LinkArray n} (h : M.K (M.K A) = 0) : M.K A = 0 := by
  have hz : ⟪M.weight (M.K A), M.weight (M.K A)⟫ = 0 := by
    rw [weighted_symmetric, h, map_zero, inner_zero_right]
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hz
  exact M.weight.injective (hz.trans (map_zero M.weight).symm)

/-- Równość jąder pierwszej i drugiej potęgi wyklucza łańcuchy
przy +1 na przestrzeni obserwabli, niezależnie od wartości CFL. -/
theorem physical_one_semisimple (dt : ℝ) (u : LinearMap.range M.observe) :
    ((M.physicalStep dt - 1) ^ (2 : ℕ) : Module.End ℝ (LinearMap.range M.observe)) u = 0 ↔
       (M.physicalStep dt - 1) u = 0 := by
  rw [sq, mul_apply_eq_comp]
  constructor
  · intro h
    obtain ⟨s, rfl⟩ := M.measured_surjective u
    rw [M.physical_difference dt s] at h ⊢
    rw [M.measured_zero_iff]
    rcases eq_or_ne dt 0 with rfl | hd
    · rw [yee_apply, step_eq]
      simp
    · have hh := (M.physical_fixed_iff hd (M.yee dt s - s)).mp (sub_eq_zero.mp h)
      have hdif : (M.yee dt s - s).2 = M.K (dt • (s.1 - (dt / 2) • s.2)) := by
        rw [yee_apply, step_eq]
        simp
      have hk := hh.2
      refine ⟨?_, hh.1⟩
      rw [hdif] at hk ⊢
      exact M.K_sq_zero hk
  · intro h
    rw [h, map_zero]

end Medium
end SeedCore.V5.B5CFL

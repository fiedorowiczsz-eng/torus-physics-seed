import SeedCore.V5.Optics.B5CFLBoundary
import SeedCore.V5.Optics.B5CFLPhysical

/-!
Widmo na obserwablach. Dla pomiaru F i przyrostu G zachodzą równości
GF = Y − I, FG = Yₚ − I. Pary te przenoszą mody przy z ≠ 1 oraz bloki
Jordana przy −1 w obu kierunkach. Wartość 1 pozostaje w widmie dzięki
harmonicznemu polu elektrycznemu, mimo usunięcia dryfu potencjału.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5CFL

open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open Matrix Module.End

/-- Przeniesienie mnożnika innego niż 1 przez faktoryzację przyrostów. -/
theorem transfer_spectrum {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : Module.End ℂ X} {B : Module.End ℂ Y} {F : X →ₗ[ℂ] Y} {G : Y →ₗ[ℂ] X}
    (hA : G.comp F = A - 1) (hB : F.comp G = B - 1) {z : ℂ} (hz : z ≠ 1)
    (h : z ∈ spectrum ℂ A) : z ∈ spectrum ℂ B := by
  obtain ⟨x, hx, hn⟩ := (hasEigenvalue_iff_mem_spectrum.mpr h).exists_hasEigenvector
  have he : G (F x) = (z - 1) • x := by
    rw [← LinearMap.comp_apply, hA, LinearMap.sub_apply, one_apply_eq_self,
      mem_eigenspace_iff.mp hx, sub_smul, one_smul]
  apply hasEigenvalue_iff_mem_spectrum.mp
  apply hasEigenvalue_of_hasEigenvector (x := F x)
  constructor
  · have hh : (B - 1) (F x) = (z - 1) • F x := by
      rw [← hB, LinearMap.comp_apply, he, map_smul]
    rw [LinearMap.sub_apply, one_apply_eq_self, sub_smul, one_smul] at hh
    exact mem_eigenspace_iff.mpr (sub_left_inj.mp hh)
  · intro h0
    rw [h0, map_zero] at he
    exact smul_ne_zero (sub_ne_zero.mpr hz) hn he.symm

/-- Przeniesienie całego bloku zachowuje niezależność obu wektorów. -/
theorem transfer_jordan {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    {A : Module.End ℝ X} {B : Module.End ℝ Y} {F : X →ₗ[ℝ] Y} {G : Y →ₗ[ℝ] X}
    (hA : G.comp F = A - 1) (hB : F.comp G = B - 1)
    (h : ∃ J : (Fin 2 → ℝ) →ₗ[ℝ] X, Function.Injective J ∧ ∀ v, A (J v) = J (jordanNeg *ᵥ v)) :
    ∃ J : (Fin 2 → ℝ) →ₗ[ℝ] Y, Function.Injective J ∧ ∀ v, B (J v) = J (jordanNeg *ᵥ v) := by
  obtain ⟨J, hi, hj⟩ := h
  have hu : IsUnit (jordanNeg - 1) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [jordanNeg, Matrix.det_fin_two]
  have hg (v : Fin 2 → ℝ) : G (F (J v)) = J ((jordanNeg - 1) *ᵥ v) := by
    rw [← LinearMap.comp_apply, hA, LinearMap.sub_apply, one_apply_eq_self, hj,
      Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
  refine ⟨F.comp J, ?_, ?_⟩
  · intro v w he
    apply mulVec_injective_of_isUnit hu
    apply hi
    rw [← hg, ← hg]
    exact congrArg G he
  · intro v
    have hh : (B - 1) (F (J v)) = F ((A - 1) (J v)) := by rw [← hA, ← hB]; rfl
    rw [LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self,
      one_apply_eq_self, hj, map_sub] at hh
    exact sub_left_inj.mp hh

namespace Medium

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (M : Medium n)

/-- Przyrost potencjału i pola jest jednoznacznie wyznaczony przez obserwable. -/
def increment (dt : ℝ) : LinearMap.range M.observe →ₗ[ℝ] State n :=
  let h : LinearMap.ker M.observe ≤ LinearMap.ker (M.yee dt - 1) := by
    intro s hs
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (M.invisible_fixed dt (s := s) hs))
  ((LinearMap.ker M.observe).liftQ (M.yee dt - 1) h).comp
    M.observe.quotKerEquivRange.symm.toLinearMap

theorem increment_measured (dt : ℝ) (s : State n) :
    M.increment dt (M.measured s) = M.yee dt s - s := by
  have he : M.observe.quotKerEquivRange.symm (M.measured s) = (LinearMap.ker M.observe).mkQ s :=
    M.observe.quotKerEquivRange.symm_apply_apply ((LinearMap.ker M.observe).mkQ s)
  rw [increment, LinearMap.comp_apply, LinearEquiv.coe_coe, he]
  rfl

theorem increment_observe (dt : ℝ) :
    (M.increment dt).comp M.observe.rangeRestrict = M.yee dt - 1 := by
  apply LinearMap.ext
  exact M.increment_measured dt

theorem observe_increment (dt : ℝ) :
    M.observe.rangeRestrict.comp (M.increment dt) = M.physicalStep dt - 1 := by
  apply LinearMap.ext
  intro u
  obtain ⟨s, rfl⟩ := M.measured_surjective u
  rw [LinearMap.comp_apply, increment_measured, map_sub, LinearMap.sub_apply,
    one_apply_eq_self, physical_step]
  rfl

theorem physical_jordan_iff (dt : ℝ) :
    (∃ J : (Fin 2 → ℝ) →ₗ[ℝ] LinearMap.range M.observe, Function.Injective J ∧
      ∀ v, M.physicalStep dt (J v) = J (jordanNeg *ᵥ v)) ↔ M.HasJordan dt :=
  ⟨transfer_jordan (M.observe_increment dt) (M.increment_observe dt),
    transfer_jordan (M.increment_observe dt) (M.observe_increment dt)⟩

theorem physical_one_mem (dt : ℝ) :
    (1 : ℂ) ∈ spectrum ℂ ((M.physicalStep dt).baseChange ℂ) := by
  obtain ⟨P, hn, hp, _⟩ := M.harmonic_exists
  have hv : HasEigenvector (M.physicalStep dt) 1 (M.measured (0, P)) := by
    constructor
    · rw [mem_eigenspace_iff, one_smul, physical_step]
      apply Subtype.ext
      apply (M.observe_eq_iff _ _).mpr
      have hh := (M.drift_energy dt (map_zero M.K) hp 1).2
      exact ⟨hh.1, fun a b x => (hh.2 a b x).trans (by simp [flux])⟩
    · intro hz
      have h0 : M.observe (0, P) = 0 := congrArg Subtype.val hz
      exact hn ((M.observe_zero_iff _).mp h0).1
  have hr := (hasEigenvalue_iff_isRoot_charpoly _ _).mp (hasEigenvalue_of_hasEigenvector hv)
  rw [← hasEigenvalue_iff_mem_spectrum, hasEigenvalue_iff_isRoot_charpoly,
    LinearMap.charpoly_baseChange]
  simpa only [map_one] using Polynomial.IsRoot.map (algebraMap ℝ ℂ) hr

/-- Równość zbiorów widmowych, bez utożsamiania krotności przy +1. -/
theorem physical_spectrum (dt : ℝ) :
    spectrum ℂ ((M.physicalStep dt).baseChange ℂ) = spectrum ℂ ((M.yee dt).baseChange ℂ) := by
  have ha := congrArg (fun U : Module.End ℝ (State n) => U.baseChange ℂ) (M.increment_observe dt)
  have hb := congrArg (fun U : Module.End ℝ (LinearMap.range M.observe) => U.baseChange ℂ)
    (M.observe_increment dt)
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_sub, LinearMap.baseChange_one] at ha hb
  ext z
  rcases eq_or_ne z 1 with rfl | hz
  · exact iff_of_true (M.physical_one_mem dt) (M.yee_one_mem dt)
  exact ⟨transfer_spectrum hb ha hz, transfer_spectrum ha hb hz⟩

theorem physical_radius (dt : ℝ) :
    spectralRadius ℂ ((M.physicalStep dt).baseChange ℂ) =
      spectralRadius ℂ ((M.yee dt).baseChange ℂ) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, physical_spectrum]

end Medium
end SeedCore.V5.B5CFL

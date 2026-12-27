import SeedCore.V5.Fock.B6Action
import SeedCore.V5.Fock.B6FockModes

/-!
Identify the unit quaternions with the same sphere and the same
two-sided action as in the actual Fock integral. No rescaling of its
surface measure is implicit in this identification.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

def unitSphere : UnitQuat ≃ₜ S where
  toFun u := ⟨coordIsometry u.val,by
    rw [Metric.mem_sphere,dist_zero_right,coordIsometry.norm_map,unitQuat_norm]⟩
  invFun v := ⟨coordIsometry.symm v.val,(mem_unitQuat_iff_norm _).mpr
    (by rw [coordIsometry.symm.norm_map,B6Fock.norm_one])⟩
  left_inv u := Subtype.ext (coordIsometry.symm_apply_apply _)
  right_inv v := Subtype.ext (coordIsometry.apply_symm_apply _)
  continuous_toFun := (coordIsometry.continuous.comp continuous_subtypeVal).subtype_mk
    (fun u => by change coordIsometry u.val ∈ Metric.sphere _ _
                 rw [Metric.mem_sphere,dist_zero_right,coordIsometry.norm_map,unitQuat_norm])
  continuous_invFun := (coordIsometry.symm.continuous.comp continuous_subtypeVal).subtype_mk
    (fun v => (mem_unitQuat_iff_norm _).mpr (by
      change ‖coordIsometry.symm v.val‖ = 1
      rw [coordIsometry.symm.norm_map,B6Fock.norm_one]))

def pt : SU2 ≃ₜ S :=
  (show SU2 ≃ₜ UnitQuat from ⟨toQuat.toEquiv,continuous_toQuat,continuous_toSU2⟩).trans
    unitSphere

def base := pt 1

def move (a b : SU2) := turn (rotation (cover (a,b)))

theorem pt_val (g : SU2) : (pt g).val = coordIsometry (toQuat g).val := rfl
theorem pt_coords (g : SU2) : (pt g).val.ofLp = coords (toQuat g).val := rfl

theorem move_preserving (g h : SU2) : MeasurePreserving (move g h) surface surface :=
  rotation_preserving _

theorem move_pt (g h t : SU2) : move g h (pt t) = pt (g*t*h⁻¹) := by
  apply Subtype.ext
  apply (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
  change (turn _ (pt _)).val.ofLp = (pt _).val.ofLp
  rw [rotation_coordinates, pt_coords,cover_mulVec,pt_coords,map_mul toQuat,map_mul toQuat,map_inv toQuat]
  rfl

@[simp] theorem move_frame (g h : SU2) (u : S) :
    pt.symm (move g h u) = g * pt.symm u * h⁻¹ := by
  obtain ⟨t,rfl⟩ := pt.surjective u
  rw [move_pt,pt.symm_apply_apply,pt.symm_apply_apply]

theorem move_transitive (g : SU2) : move g 1 base = pt g := by
  rw [base,move_pt]
  simp

theorem move_fixed (g : SU2) : move g g base = base := by
  rw [base,move_pt]
  simp

theorem chord_central (g : SU2) (u : S) :
    chord base (move g g u) = chord base u := by
  simpa only [move_fixed] using (show chord (move g g base) (move g g u) = chord base u
    from rotation_chord _ _ _)

theorem chord_shift (g : SU2) (u : S) :
    chord (pt g) (move g 1 u) = chord base u := by
  simpa only [move_transitive] using (show chord (move g 1 base) (move g 1 u) = chord base u
    from rotation_chord _ _ _)

theorem integral_move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : SU2) (f : S → E) :
    (∫ u, f (move g h u) ∂surface) = ∫ u, f u ∂surface :=
  (move_preserving g h).integral_comp (move g h).measurableEmbedding f

theorem scalar_inner (g : SU2) : ⟪base.val,(pt g).val⟫ = B6Spin.scalarPart g := by
  rw [base,pt_val,pt_val,map_one,coordIsometry.inner_map_map]
  change ⟪(1:ℍ),matrixQuat g.val⟫ = _
  simp [Quaternion.inner_def,matrixQuat,B6Spin.scalarPart]

theorem same_axis (x y : S) :
    B6Spin.scalarPart ((pt.symm x)⁻¹ * pt.symm y) = ⟪x.val,y.val⟫ := by
  obtain ⟨g,rfl⟩ := pt.surjective x
  obtain ⟨h,rfl⟩ := pt.surjective y
  rw [pt.symm_apply_apply,pt.symm_apply_apply,← scalar_inner]
  have hi := (rotation (cover (g,1))).inner_map_map base.val (pt (g⁻¹*h)).val
  change ⟪(move g 1 base).val,(move g 1 (pt (g⁻¹*h))).val⟫ = _ at hi
  rw [move_transitive,move_pt,mul_inv_cancel_left,inv_one,mul_one] at hi
  exact hi.symm

end SeedCore.V5.B6Sphere

import SeedCore.V5.LiePotential.BchAOrthogonalEdges

/-!
# Jawne logarytmy na wszystkich krawędziach

Poziome i pionowe skoki zależą wyłącznie od dwóch stron każdej granicy.
Wewnątrz stałego obszaru wybieramy logarytm zero. Na granicy kierunek
przejścia wyznacza znak logarytmu.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Orthogonal

open Mirror (X Y X_spec Y_spec)


theorem corner_unitary (p r : Bool) : IsUnitaryMat (corner p r) := by
  cases p <;> cases r
  · simp [corner,IsUnitaryMat]
  · exact adjoint_unitary (su2_dagger W_su2)
  · exact adjoint_unitary (su2_dagger U_su2)
  · exact adjoint_unitary (su2_dagger (su2_mul W_su2 W_su2))

def horizontal (p r : Bool) : Color :=
  let Z := if r then eighth else quarter north
  if p then -Z else Z

def vertical (p r : Bool) : Color :=
  let Z := if p then quarter Y else eighth
  if r then -Z else Z

def along (p p' r : Bool) : Color := if p = p' then 0 else horizontal p r
def across (p r r' : Bool) : Color := if r = r' then 0 else vertical p r

def face (p p' r r' : Bool) : Color :=
  if p = p' then 0 else if r = r' then 0 else target p r

theorem horizontal_link (p r : Bool) :
    connects 1 (horizontal p r) (corner p r) (corner (!p) r) := by
  have he : connects 1 (horizontal false r) (corner false r) (corner true r) := by
    cases r
    · simp [connects,horizontal,corner,U,quarter_link north_unit]
    · simp [connects,horizontal,corner,eighth_link,cancel_dagger (adjoint_unitary W_su2)]
  cases p
  · exact he
  · exact reverse_link he

theorem vertical_link (p r : Bool) :
    connects 1 (vertical p r) (corner p r) (corner p (!r)) := by
  have he : connects 1 (vertical p false) (corner p false) (corner p true) := by
    cases p
    · simp [connects,vertical,corner,eighth_link]
    · simp [connects,vertical,corner,V_edge,V,quarter_link Y_spec.1]
  cases r
  · exact he
  · exact reverse_link he

theorem different : ∀ {p r : Bool}, p ≠ r → r = !p := by decide

theorem along_link (p p' r : Bool) : connects 1 (along p p' r) (corner p r) (corner p' r) := by
  by_cases hp : p = p'
  · subst p'
    simp [along,connects,link_zero,(corner_unitary p r).2]
  rw [along,ite_eq_right hp]
  have he : p' = !p := different hp
  rw [he]
  exact horizontal_link p r

theorem across_link (p r r' : Bool) : connects 1 (across p r r') (corner p r) (corner p r') := by
  by_cases hr : r = r'
  · subst r'
    simp [across,connects,link_zero,(corner_unitary p r).2]
  rw [across,ite_eq_right hr]
  have he : r' = !r := different hr
  rw [he]
  exact vertical_link p r

theorem face_value (p p' r r' : Bool) :
    along p p' r + across p' r r' - along p p' r' - across p r r' = face p p' r r' := by
  by_cases hp : p = p'
  · subst p'
    simp [along,face]
  by_cases hr : r = r'
  · subst r'
    simp [across,face]
  simp only [along,across,face,ite_eq_right hp,ite_eq_right hr]
  have hx : p' = !p := different hp
  have hy : r' = !r := different hr
  rw [hx,hy]
  cases p <;> cases r <;> simp [horizontal,vertical,target,baseCurl,← eighth_double] <;> abel

def Minimizes (R Z : Color) : Prop :=
  lengthSq R ≤ lengthSq Z ∧ (lengthSq Z = lengthSq R → Z = R)

theorem zero_minimizes (Z : Color) : Minimizes 0 Z := by
  have he : lengthSq 0 = 0 := by simp [lengthSq,trPair]
  unfold Minimizes
  rw [he]
  refine ⟨trPair_nonneg _,fun h => ?_⟩
  by_contra hn
  exact (trPair_pos hn).ne' h

theorem face_minimizes (p p' r r' : Bool) {A B C D : Color}
    (ha : connects 1 A (corner p r) (corner p' r))
    (hb : connects 1 B (corner p' r) (corner p' r'))
    (hc : connects 1 C (corner p r') (corner p' r'))
    (hd : connects 1 D (corner p r) (corner p r')) :
    Minimizes (face p p' r r') (A+B-C-D) := by
  by_cases hp : p = p'
  · rw [face,ite_eq_left hp]
    exact zero_minimizes _
  by_cases hr : r = r'
  · rw [face,ite_eq_right hp,ite_eq_left hr]
    exact zero_minimizes _
  rw [face,ite_eq_right hp,ite_eq_right hr]
  have hx : p' = !p := different hp
  have hy : r' = !r := different hr
  rw [hx] at ha hb hc
  rw [hy] at hb hc hd
  rcases wall_optimal p r ha hb hc hd with he | he
  · exact ⟨le_of_eq (congrArg lengthSq he.symm),fun _ => he⟩
  · have hh : lengthSq (target p r) < lengthSq (A+B-C-D) := by
      rw [target_length]
      linarith [sq_pos_of_pos Real.pi_pos]
    exact ⟨hh.le,fun h => (hh.ne' h).elim⟩

end Orthogonal

end SeedCore.V5.BchA

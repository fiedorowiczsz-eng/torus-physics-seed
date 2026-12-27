import SeedCore.V5.LiePotential.BchAOrthogonal

/-!
# Granica osiągalna na każdej orientacji ściany

Znak rotacji przy zamianie zwrotu dowolnej osi zmienia się.
Wśród wszystkich niezależnych wyborów gałęzi minimalną długość
daje tylko jedna wartość rotacji, choć podniesień może być wiele.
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

variable {A B C D : Color}

theorem combined (hc : link 1 C = W) (hd : link 1 D = W) :
    link 1 (C+D) = hopfRot (Real.pi/2) X := by
  have hn : Real.sin (Real.pi/4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have he : Commute C.val D.val := by
    rw [logarithm_on_axis X_spec.1 hn hc,logarithm_on_axis X_spec.1 hn hd,
      Submodule.coe_smul,Submodule.coe_smul]
    exact ((Commute.refl _).smul_left _).smul_right _
  rw [link_add 1 he,hc,hd,square_W]

def Best (Z R : Color) : Prop := Z = R ∨ 11 * Real.pi^2 / 4 ≤ lengthSq Z

theorem Best.reverse {Z R : Color} (h : Best (-Z) R) : Best Z (-R) := by
  rcases h with he | he
  · exact Or.inl (neg_eq_iff_eq_neg.mp he)
  · exact Or.inr (by rwa [lengthSq_neg] at he)

theorem base_optimal (ha : link 1 A = U) (hb : link 1 B = V)
    (hc : link 1 C = W) (hd : link 1 D = W) : Best (A+B-C-D) baseCurl := by
  obtain ⟨z,hz,hz',hz''⟩ := quarter_log north_unit ha
  obtain ⟨y,hy,hy',hy''⟩ := quarter_log Y_spec.1 hb
  obtain ⟨x,hx,hx',hx''⟩ := quarter_log X_spec.1 (combined hc hd)
  rw [← sub_add_eq_sub_sub,hz,hy,hx]
  rcases hz'' with rfl | hz''
  · rcases hy'' with rfl | hy''
    · rcases hx'' with rfl | hx''
      · exact Or.inl rfl
      · exact Or.inr (by rw [pythagoras]; linarith)
    · exact Or.inr (by rw [pythagoras]; linarith)
  · exact Or.inr (by rw [pythagoras]; linarith)

def corner (p r : Bool) : Mat2 :=
  if p then (if r then (W*W)ᴴ else Uᴴ) else (if r then Wᴴ else 1)

def target (p r : Bool) : Color :=
  if p then -(if r then -baseCurl else baseCurl) else if r then -baseCurl else baseCurl

theorem target_length (p r : Bool) : lengthSq (target p r) = 3 * Real.pi^2 / 4 := by
  cases p <;> cases r <;> simp [target,lengthSq_neg,base_length]

theorem corner_optimal
    (ha : connects 1 A (corner false false) (corner true false))
    (hb : connects 1 B (corner true false) (corner true true))
    (hc : connects 1 C (corner false true) (corner true true))
    (hd : connects 1 D (corner false false) (corner false true)) :
    Best (A+B-C-D) baseCurl := by
  simp [connects,corner,V_edge,cancel_dagger (adjoint_unitary W_su2)] at ha hb hc hd
  exact base_optimal ha hb hc hd

theorem row_optimal (r : Bool)
    (ha : connects 1 A (corner false r) (corner true r))
    (hb : connects 1 B (corner true r) (corner true (!r)))
    (hc : connects 1 C (corner false (!r)) (corner true (!r)))
    (hd : connects 1 D (corner false r) (corner false (!r))) :
    Best (A+B-C-D) (target false r) := by
  cases r
  · exact corner_optimal ha hb hc hd
  · have he := corner_optimal hc (reverse_link hb) ha (reverse_link hd)
    rw [show C + -B - A - -D = -(A+B-C-D) by abel] at he
    exact Best.reverse he

theorem wall_optimal (p r : Bool)
    (ha : connects 1 A (corner p r) (corner (!p) r))
    (hb : connects 1 B (corner (!p) r) (corner (!p) (!r)))
    (hc : connects 1 C (corner p (!r)) (corner (!p) (!r)))
    (hd : connects 1 D (corner p r) (corner p (!r))) :
    Best (A+B-C-D) (target p r) := by
  cases p
  · exact row_optimal r ha hb hc hd
  · have he := row_optimal r (reverse_link ha) hd (reverse_link hc) hb
    rw [show -A + D - -C - B = -(A+B-C-D) by abel] at he
    exact Best.reverse he

end Orthogonal

end SeedCore.V5.BchA

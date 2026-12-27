import SeedCore.V5.FaceFlux.FaceBCurl

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Jawna siła na krawędzi. Każde z ramion daje wkład od krawędzi
wychodzącej i od poprzedniej podstawy. Dowód sprzężenia nie wymaga
niezależności czynników w pętli ani nawet unitarności rozszerzonych łączy.
-/

variable {n : Fin 3 → ℕ}

def pairing (B E : Electric n) : ℝ := ∑ a, ∑ x, trPair (B a x).val (E a x).val

theorem metric_pairing (E : Electric n) (p : Mom n) : metric (E,0) p = pairing E p.1 := by
  rw [metric_apply,momentumForm]
  have h (K : Color) : trPair 0 K.val = 0 := by simp [trPair]
  simp only [Pi.zero_apply,Submodule.coe_zero,h,Finset.sum_const_zero,add_zero,pairing]

theorem pairing_comm (B E : Electric n) : pairing B E = pairing E B :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => trPair_comm _ _

theorem pairing_ext {B D : Electric n} (h : ∀ E, pairing B E = pairing D E) : B = D := by
  have he : (B,(0 : Scalar n)) = (D,0) := by
    apply metric_ext
    intro w
    rw [metric_pairing,metric_pairing,h]
  exact congrArg Prod.fst he

theorem pairing_sub (B D E : Electric n) :
    pairing (B-D) E = pairing B E - pairing D E := by
  simp only [pairing,Pi.sub_apply,Submodule.coe_sub,trPair_sub_left,Finset.sum_sub_distrib]

theorem cycle_sum (f : Fin 3 → ℝ) : (∑ a, f (a+1)) = ∑ a, f a := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change f 1 + f 2 + f 0 = _
  ring

theorem predecessor : ∀ a : Fin 3, a+1-1 = a := by decide

variable [∀ a, NeZero (n a)]

def incoming (U : Links n) (B : Scalar n) (a : Fin 3) (x : Sites n) : Color :=
  carry (U a (before a x))ᴴ (B (before a x))

theorem incoming_pair (U : Links n) (B E : Scalar n) (a : Fin 3) :
    (∑ x, trPair (incoming U B a x).val (E x).val) =
      ∑ x, trPair (B x).val (carry (U a x) (E (after a x))).val := by
  let f := fun x => trPair (B x).val (carry (U a x) (E (after a x))).val
  have he : (∑ x, f (before a x)) = ∑ x, f x := Equiv.sum_comp (translation (n := n) a).symm f
  simp only [f,after_before,carry_pair_right] at he
  simpa only [incoming,carry_pair_right] using he

def firstForce (U : Links n) (B : Faces n) : Electric n :=
  fun a x => B a x + incoming U (B (a-1)) (a-1) x

def secondForce (U : Links n) (B : Faces n) : Electric n :=
  fun a x => B (a-1) x + incoming U (B a) (a+1) x

theorem firstForce_pair (U : Links n) (B : Faces n) (E : Electric n) :
    pairing (firstForce U B) E =
      ∑ a, ∑ x, trPair (B a x).val (arm U E a (a+1) x).val := by
  simp only [pairing,firstForce,arm,Submodule.coe_add,trPair_add_left,trPair_add,
    Finset.sum_add_distrib]
  rw [← cycle_sum (fun a => ∑ x, trPair (incoming U (B (a-1)) (a-1) x).val (E a x).val)]
  simp only [predecessor,incoming_pair]

theorem secondForce_pair (U : Links n) (B : Faces n) (E : Electric n) :
    pairing (secondForce U B) E =
      ∑ a, ∑ x, trPair (B a x).val (arm U E (a+1) a x).val := by
  simp only [pairing,secondForce,arm,Submodule.coe_add,trPair_add_left,trPair_add,
    Finset.sum_add_distrib]
  rw [← cycle_sum (fun a => ∑ x, trPair (B (a-1) x).val (E a x).val)]
  simp only [predecessor,incoming_pair]

def pull (frame : Mat2 → Mat2) (U : Links n) (B : Faces n) : Faces n :=
  fun a x => carry (frame (plaquette U a (a+1) x))ᴴ (B a x)

/-- Sprzężenie względem sumy znormalizowanych metryk koloru. -/
def curlAdj (s : Side) (U : Links n) (B : Faces n) : Electric n :=
  firstForce U (pull (firstFrame s) U B) - secondForce U (pull (secondFrame s) U B)

theorem adjoint_pair (s : Side) (U : Links n) (B : Faces n) (E : Electric n) :
    pairing (curlAdj s U B) E = pairing B (curl s U E) := by
  rw [curlAdj,pairing_sub,firstForce_pair,secondForce_pair]
  simp only [pairing,curl,faceCurl,rotation,Submodule.coe_sub,trPair_sub,carry_pair_right,
    Finset.sum_sub_distrib,pull]

theorem adjoint_unique (s : Side) (U : Links n) (B : Faces n) (F : Electric n) :
    (∀ E, pairing F E = pairing B (curl s U E)) ↔ F = curlAdj s U B := by
  constructor
  · intro h
    exact pairing_ext fun E => (h E).trans (adjoint_pair s U B E).symm
  · rintro rfl
    exact adjoint_pair s U B

end SeedCore.V5.FaceB

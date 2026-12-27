import SeedCore.V5.LiePotential.BchAOrthogonalSteps

/-!
# Realizacja na całym torusie

Używamy dwóch pierwszych osi. Gdy pewna krawędź nie przecina swojej
granicy, jej reprezentantem jest zero. Każda ściana otrzymuje naraz
własną minimalną rotację. Na pozostałych płaszczyznach rotacja znika.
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

open SeedCore.L3_LatticeHodge (after_comm)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]

def frames (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] : Gauge n :=
  corners 0 1 U_su2 W_su2

def chosen (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] : Potential n :=
  fun i x => if i = 0 then along (side 0 x) (side 0 (after 0 x)) (side 1 x)
    else if i = 1 then across (side 0 x) (side 1 x) (side 1 (after 1 x)) else 0

def oriented (x : Sites n) : Color :=
  face (side 0 x) (side 0 (after 0 x)) (side 1 x) (side 1 (after 1 x))

theorem node_at (x : Sites n) : (frames n).val x = corner (side 0 x) (side 1 x) := by
  by_cases ha : x 0 = 0 <;> by_cases hb : x 1 = 0 <;>
    simp [frames,corners,corner,side,ha,hb]

theorem chosen_connect (i : Fin 3) (x : Sites n) :
    connects 1 (chosen n i x) ((frames n).val x) ((frames n).val (after i x)) := by
  rw [node_at,node_at]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · rw [side_other (by decide : (1 : Fin 3) ≠ 0)]
    exact along_link _ _ _
  · rw [side_other (by decide : (0 : Fin 3) ≠ 1)]
    exact across_link _ _ _
  · rw [side_other (by decide : (0 : Fin 3) ≠ 2),side_other (by decide : (1 : Fin 3) ≠ 2)]
    simp [connects,chosen,link_zero,(corner_unitary _ _).2]

theorem chosen_lifts (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    Lifts 1 (frames n) 0 (chosen n) := by
  funext i x
  simpa only [project,nonAbelianGaugeTransform,Pi.zero_apply,link_zero,Matrix.mul_one,
    connects] using chosen_connect i x

theorem chosen_plane (x : Sites n) : curl (chosen n) 0 1 x = oriented x := by
  have ha : side 0 (after 0 (after 1 x)) = side 0 (after 0 x) := by
    rw [after_comm,side_other (by decide : (0 : Fin 3) ≠ 1)]
  have hb : side 1 (after 1 (after 0 x)) = side 1 (after 1 x) := by
    rw [after_comm,side_other (by decide : (1 : Fin 3) ≠ 0)]
  simp only [curl,chosen,ite_true,ite_false,show (1 : Fin 3) ≠ 0 by decide,
    side_other (by decide : (0 : Fin 3) ≠ 1),side_other (by decide : (1 : Fin 3) ≠ 0),ha,hb]
  exact face_value _ _ _ _

theorem chosen_passive (i : Fin 3) (x : Sites n) : curl (chosen n) i 2 x = 0 := by
  have hs (j : Fin 3) (hj : j ≠ 2) :
      side j (after j (after 2 x)) = side j (after j x) := by rw [after_comm,side_other hj]
  have he : chosen n i (after 2 x) = chosen n i x := by
    simp only [chosen,hs 0 (by decide),hs 1 (by decide),
      side_other (by decide : (0 : Fin 3) ≠ 2),side_other (by decide : (1 : Fin 3) ≠ 2)]
  have hz (y : Sites n) : chosen n 2 y = 0 := by simp [chosen]
  rw [curl,he,hz,hz,add_zero,sub_self,sub_zero]

theorem plane_minimizes {P : Potential n} (hl : Lifts 1 (frames n) 0 P) (x : Sites n) :
    Minimizes (curl (chosen n) 0 1 x) (curl P 0 1 x) := by
  have he (i : Fin 3) (y : Sites n) :
      connects 1 (P i y) ((frames n).val y) ((frames n).val (after i y)) := by
    simpa only [connects,nonAbelianGaugeTransform,project,Pi.zero_apply,link_zero,Matrix.mul_one]
      using congrFun (congrFun hl i) y
  have h₁ := he 0 x
  have h₂ := he 1 (after 0 x)
  have h₃ := he 0 (after 1 x)
  have h₄ := he 1 x
  rw [after_comm 0 1 x] at h₃
  have hb : side 1 (after 1 (after 0 x)) = side 1 (after 1 x) := by
    rw [after_comm,side_other (by decide : (1 : Fin 3) ≠ 0)]
  simp only [node_at,side_other (by decide : (0 : Fin 3) ≠ 1),
    side_other (by decide : (1 : Fin 3) ≠ 0),hb] at h₁ h₂ h₃ h₄
  rw [chosen_plane]
  exact face_minimizes _ _ _ _ h₁ h₂ h₃ h₄

theorem reverse_curl (P : Potential n) (i j : Fin 3) (x : Sites n) :
    curl P j i x = -curl P i j x := by unfold curl; abel

theorem reverse_minimizes {R Z : Color} (h : Minimizes R Z) : Minimizes (-R) (-Z) := by
  unfold Minimizes
  rw [lengthSq_neg,lengthSq_neg]
  exact ⟨h.1,fun e => congrArg Neg.neg (h.2 e)⟩

theorem diagonal_zero (P : Potential n) (i : Fin 3) (x : Sites n) :
    curl P i i x = 0 := by simp [curl]

theorem all_minimize {P : Potential n} (hl : Lifts 1 (frames n) 0 P)
    (i j : Fin 3) (x : Sites n) :
    Minimizes (curl (chosen n) i j x) (curl P i j x) := by
  by_cases h : i = j
  · subst j
    rw [diagonal_zero]
    exact zero_minimizes _
  by_cases hi : i = 2
  · subst i
    rw [reverse_curl,chosen_passive,neg_zero]
    exact zero_minimizes _
  by_cases hj : j = 2
  · subst j
    rw [chosen_passive]
    exact zero_minimizes _
  have hor : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact plane_minimizes hl x
  · rw [reverse_curl,reverse_curl P]
    exact reverse_minimizes (plane_minimizes hl x)

end Orthogonal

end SeedCore.V5.BchA

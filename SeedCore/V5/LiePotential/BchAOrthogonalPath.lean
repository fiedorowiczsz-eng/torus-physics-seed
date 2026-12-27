import SeedCore.V5.LiePotential.BchAOrthogonalSharp
import SeedCore.V5.LiePotential.BchACircle

/-!
# Ciągłe rodziny podniesień tego samego czystego cechowania

Na trzeciej osi wszystkie łącza są jednostkowe. Wstawiamy na nich
jednakowe pełne obroty i w jednym węźle zmieniamy oś takiego obrotu
w sposób ciągły. Łącza i wszystkie zwarte plakietki pozostają te same.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair}

def windingLog (hu : normSq u = 1) (k : ℤ) (t : ℝ) : Color :=
  halfCircle hu ((k : ℝ)⁻¹) t

theorem winding_link (hu : normSq u = 1) (k : ℤ) (t : ℝ) :
    link 1 (windingLog hu k t) = 1 := by
  let h := adjoint_unitary (frame_su2 hu)
  change link 1 (adj h ((2 * Real.pi / (k : ℝ)⁻¹) • fromSeed (meridian t))) = 1
  rw [link_conjugate,div_inv_eq_mul,mul_comm (2 * Real.pi),full_rotation (meridian_unit t) k,
    Matrix.mul_one,h.2]

theorem winding_start (hu : normSq u = 1) (k : ℤ) :
    windingLog hu k 0 = (k * (2 * Real.pi)) • fromSeed u := by
  rw [windingLog,(halfCircle_endpoints hu _).1,div_inv_eq_mul,mul_comm]

theorem winding_end (hu : normSq u = 1) (k : ℤ) :
    windingLog hu k (Real.pi/2) = -windingLog hu k 0 := by
  rw [windingLog,windingLog,(halfCircle_endpoints hu _).1,(halfCircle_endpoints hu _).2]

def path (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (hu : normSq u = 1) (k : ℤ) (t : ℝ) :
    Potential n := fun i x =>
  if i = 2 then (if x = 0 then windingLog hu k t else windingLog hu k 0) else chosen n i x

theorem path_lifts (hu : normSq u = 1) (k : ℤ) (t : ℝ) :
    Lifts 1 (frames n) 0 (path n hu k t) := by
  have he := chosen_lifts n
  rw [Lifts] at he ⊢
  rw [← he]
  funext i x
  by_cases hi : i = 2
  · subst i
    by_cases hx : x = 0 <;> simp [project,path,hx,winding_link,chosen,link_zero]
  · simp [project,path,hi]

theorem path_continuous (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (hu : normSq u = 1) (k : ℤ) :
    Continuous (path n hu k) := by
  refine continuous_pi fun i => continuous_pi fun x => ?_
  by_cases hi : i = 2
  · by_cases hx : x = 0
    · simp only [path,ite_eq_left hi,ite_eq_left hx]
      exact halfCircle_cont hu _
    · simp only [path,ite_eq_left hi,ite_eq_right hx]
      exact continuous_const
  · simp only [path,ite_eq_right hi]
    exact continuous_const

theorem path_start (hu : normSq u = 1) (k : ℤ) :
    energy (path n hu k 0) = energy (chosen n) := by
  have he (i : Fin 3) (x : Sites n) : path n hu k 0 i x =
      chosen n i x + if i = 2 then windingLog hu k 0 else 0 := by
    by_cases hi : i = 2
    · subst i
      simp [path,chosen]
    · simp [path,hi]
  apply (chosen_compare (path_lifts hu k 0)).2.mpr
  funext i j x
  simp only [curl,he]
  abel

theorem path_corner (ha : 1 < n 0) (hu : normSq u = 1) (k : ℤ) :
    curl (path n hu k (Real.pi/2)) 0 2 0 = (2 * (k * (2 * Real.pi))) • fromSeed u := by
  have hx : after 0 (0 : Sites n) ≠ 0 := fun h => coord_ne ha (congrFun h 0)
  have he : chosen n 0 0 = chosen n 0 (after 2 0) := by
    have hh := chosen_passive (n := n) 0 0
    have hz (x : Sites n) : chosen n 2 x = 0 := by simp [chosen]
    rw [curl,hz,hz,add_zero,sub_zero] at hh
    exact sub_eq_zero.mp hh
  simp only [curl,path,ite_eq_right (by decide : (0 : Fin 3) ≠ 2),ite_true,ite_eq_right hx,
    he,winding_end,winding_start,two_mul,add_smul]
  abel

theorem path_end (ha : 1 < n 0) (hu : normSq u = 1) (k : ℤ) :
    (2 * (k * (2 * Real.pi)))^2 ≤ 2 * energy (path n hu k (Real.pi/2)) := by
  have h := face_le_energy (path n hu k (Real.pi/2)) (by decide : (0 : Fin 3) ≠ 2) 0
  rwa [path_corner ha,lengthSq,axial_length hu] at h

end Orthogonal

end SeedCore.V5.BchA

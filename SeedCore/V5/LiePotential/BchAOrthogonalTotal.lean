import SeedCore.V5.LiePotential.BchAOrthogonalGrid
import SeedCore.V5.LiePotential.BchAWalls

/-!
# Dokładna wartość na wszystkich warstwach

Na każdej warstwie aktywne są cztery przecięcia granic. Każde
przecięcie daje 3π²/4 w kwadracie rotacji, ze współczynnikiem 1/2
po uwzględnieniu obu orientacji w energii.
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

open SeedCore.V5.B1Restrict (faceSum faceSum_sub faceSum_nonneg faceSum_zero_iff)
variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]

theorem chosen_compare {P : Potential n} (hl : Lifts 1 (frames n) 0 P) :
    energy (chosen n) ≤ energy P ∧
      (energy P = energy (chosen n) ↔ curl P = curl (chosen n)) := by
  let F (A : Potential n) := fun i j x => lengthSq (curl A i j x)
  let G := fun i j x => F P i j x - F (chosen n) i j x
  have hn (i j : Fin 3) (x : Sites n) : 0 ≤ G i j x := sub_nonneg.mpr (all_minimize hl i j x).1
  have he : faceSum G = faceSum (F P) - faceSum (F (chosen n)) := faceSum_sub _ _
  have hf (A : Potential n) : energy A = faceSum (F A) / 4 := rfl
  constructor
  · have h := faceSum_nonneg hn
    rw [he] at h
    rw [hf,hf]
    linarith
  constructor
  · intro h
    rw [hf,hf] at h
    have hz : faceSum G = 0 := by linarith
    funext i j x
    exact (all_minimize hl i j x).2 (sub_eq_zero.mp ((faceSum_zero_iff hn).mp hz i j x))
  · intro h
    rw [energy,energy,h]

theorem length_zero : lengthSq 0 = 0 := by simp [lengthSq,trPair]

theorem chosen_sum (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    energy (chosen n) = (∑ x : Sites n, lengthSq (oriented x)) / 2 := by
  have hs (i : Fin 3) (x : Sites n) : curl (chosen n) 2 i x = 0 := by
    rw [reverse_curl,chosen_passive,neg_zero]
  have hr (x : Sites n) : curl (chosen n) 1 0 x = -oriented x := by
    rw [reverse_curl,chosen_plane]
  change faceSum (fun i j x => lengthSq (curl (chosen n) i j x)) / 4 = _
  simp only [faceSum,Fin.sum_univ_three,diagonal_zero,chosen_passive,hs,hr,chosen_plane,
    lengthSq_neg,length_zero,Finset.sum_const_zero,add_zero,zero_add]
  ring

theorem on_border {i : Fin 3} {x : Sites n} (h : side i x ≠ side i (after i x)) :
    ∃ p, x i = boundaryIndex (n i) p := by
  by_cases hz : x i = 0
  · exact ⟨false,hz⟩
  have he : after i x i = 0 := by
    by_contra hn
    exact h (by simp [side,hn,hz])
  simp only [after,Function.update_self] at he
  exact ⟨true,eq_neg_of_add_eq_zero_left he⟩

theorem off_intersection (x : Sites n)
    (hx : x ∉ Finset.univ.image (intersection n 0 1 2)) : lengthSq (oriented x) = 0 := by
  by_cases ha : side 0 x = side 0 (after 0 x)
  · rw [oriented,face,ite_eq_left ha,length_zero]
  by_cases hb : side 1 x = side 1 (after 1 x)
  · rw [oriented,face,ite_eq_right ha,ite_eq_left hb,length_zero]
  obtain ⟨p,hp⟩ := on_border ha
  obtain ⟨r,hr⟩ := on_border hb
  exfalso
  apply hx
  refine Finset.mem_image.mpr ⟨(p,r,x 2),Finset.mem_univ _,?_⟩
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp [intersection,hp,hr]

theorem at_intersection (ha : 1 < n 0) (hb : 1 < n 1) (j : Bool × Bool × Fin (n 2)) :
    lengthSq (oriented (intersection n 0 1 2 j)) = 3*Real.pi^2/4 := by
  let x := intersection n 0 1 2 j
  have h₀ : side 0 (after 0 x) = !side 0 x :=
    crosses_boundary (p := j.1) ha (by simp [x,intersection])
  have h₁ : side 1 (after 1 x) = !side 1 x :=
    crosses_boundary (p := j.2.1) hb (by simp [x,intersection])
  have hn : ∀ p : Bool, p ≠ !p := by decide
  change lengthSq (oriented x) = _
  rw [oriented,face,h₀,h₁,ite_eq_right (hn _),ite_eq_right (hn _),target_length]

theorem chosen_energy (ha : 1 < n 0) (hb : 1 < n 1) :
    energy (chosen n) = 3 * n 2 * Real.pi^2 / 2 := by
  let I := intersection n 0 1 2
  let f := fun x : Sites n => lengthSq (oriented x)
  have hi : Function.Injective I :=
    intersection_injective (by decide) (by decide) (by decide) ha hb
  have he : (∑ x, f x) = ∑ j, f (I j) := by
    have h : (∑ x ∈ Finset.univ.image I, f x) = ∑ x, f x :=
      Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => off_intersection x hx)
    exact h.symm.trans (Finset.sum_image hi.injOn)
  rw [chosen_sum]
  change (∑ x, f x) / 2 = _
  rw [he]
  simp only [f,I,at_intersection ha hb,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

end Orthogonal

end SeedCore.V5.BchA

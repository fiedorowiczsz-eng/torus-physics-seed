import SeedCore.V5.LiePotential.BchAGradient

/-!
# Realizacja dwóch zamkniętych dróg na całym torusie

W każdym z czterech rodzajów wierzchołków zapamiętujemy potencjał
węzłowy i niezależną ramę zwartą. Dzięki temu lokalny rachunek
nie wymaga przemienności potencjałów na końcach krawędzi.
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

abbrev Tile := Color × Mat2

def matched (q : ℝ) (P Q : Tile) : Prop := link q (Q.1 - P.1) = P.2ᴴ * Q.2

variable {q : ℝ} {P Q R S : Tile}

theorem matched_self (q : ℝ) (h : IsSU2Mat P.2) : matched q P P := by
  rw [matched,sub_self,link_zero,h.1]

theorem matched_reverse (h : matched q P Q) : matched q Q P := by
  unfold matched at h ⊢
  rw [← neg_sub Q.1 P.1,link_neg_eq,h,conjTranspose_mul,conjTranspose_conjTranspose]

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {a b : Fin 3}

theorem matched_image (hab : a ≠ b) (x : Sites n)
    (hp : IsSU2Mat P.2) (hq : IsSU2Mat Q.2) (hr : IsSU2Mat R.2) (hs : IsSU2Mat S.2)
    (hpq : matched q P Q) (hpr : matched q P R) (hqs : matched q Q S) (hrs : matched q R S) :
    ∃ k : Gauge n, Lifts q k 0 (gradient (paint a b x P.1 Q.1 R.1 S.1)) := by
  let v : Sites n → Tile := fun y => if y a = x a then (if y b = x b then P else R)
    else (if y b = x b then Q else S)
  have he (y : Sites n) : paint a b x P.1 Q.1 R.1 S.1 y = (v y).1 := by
    unfold v paint
    split_ifs <;> rfl
  have hv (y : Sites n) : IsSU2Mat (v y).2 := by
    unfold v
    split_ifs <;> assumption
  have hc (i : Fin 3) (y : Sites n) : matched q (v y) (v (after i y)) :=
    tile_edges (matched q) hab x P Q R S (matched_self q hp) (matched_self q hq)
      (matched_self q hr) (matched_self q hs) matched_reverse hpq hpr hqs hrs i y
  let k : Gauge n := ⟨fun y => (v y).2ᴴ, fun y => su2_dagger (hv y)⟩
  refine ⟨k,?_⟩
  funext i y
  simp only [project,gradient,he,nonAbelianGaugeTransform,Pi.zero_apply,link_zero,k,Matrix.mul_one,
    conjTranspose_conjTranspose]
  exact hc i y

theorem two_paths_image (hab : a ≠ b) (x : Sites n) {A B C D : Color}
    (hs : A+B = C+D) (hp : link q A * link q B = link q D * link q C) :
    ∃ k : Gauge n, Lifts q k 0 (gradient (paint a b x 0 A D (A+B))) := by
  refine matched_image (q := q) (P := (0,1)) (Q := (A,link q A)) (R := (D,link q D))
    (S := (A+B,link q A * link q B)) hab x (by simp [IsSU2Mat]) (link_su2 _ _)
      (link_su2 _ _) (su2_mul (link_su2 _ _) (link_su2 _ _)) ?_ ?_ ?_ ?_
  · simp [matched]
  · simp [matched]
  · simp only [matched,add_sub_cancel_left,cancel_dagger (adjoint_unitary (link_su2 q A))]
  · simp only [matched,hs,add_sub_cancel_right,hp,cancel_dagger (adjoint_unitary (link_su2 q D))]

end SeedCore.V5.BchA

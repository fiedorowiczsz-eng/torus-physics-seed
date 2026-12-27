import SeedCore.V5.LiePotential.BchALower
import SeedCore.L3_LatticeHodge

/-!
# Cztery zwroty przejścia przez tę samą parę granic

Zmiana zwrotu łącza zastępuje logarytm jego przeciwnym. Wolno odwrócić
kierunek przejścia przez dowolną z dwóch granic, bo znak całej rotacji
nie wpływa na energię ściany.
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

variable {q t : ℝ} {A B C D : Color} {G H : Mat2}

def connects (q : ℝ) (A : Color) (G H : Mat2) : Prop := link q A = G * Hᴴ

theorem reverse_link (h : connects q A G H) : connects q (-A) H G := by
  have he : link q (-A) = (link q A)ᴴ := by
    rw [link,link,← Matrix.exp_conjTranspose,conjTranspose_smul,herm,Complex.star_def,
      map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_smul,Submodule.coe_neg,smul_neg]
  unfold connects at h ⊢
  rw [he,h,conjTranspose_mul,conjTranspose_conjTranspose]

def vertex (t : ℝ) (p r : Bool) : Mat2 :=
  if p then (if r then (hopfRot t tilt * hopfRot t tilt)ᴴ else (hopfRot t north)ᴴ)
  else (if r then (hopfRot t tilt)ᴴ else 1)

theorem base_edges (hp : 0 < t) (ht : t < Real.pi / 2)
    (hA : connects q A (vertex t false false) (vertex t true false))
    (hB : connects q B (vertex t true false) (vertex t true true))
    (hC : connects q C (vertex t false true) (vertex t true true))
    (hD : connects q D (vertex t false false) (vertex t false true)) :
    (24 / 25 * t * Real.sin (2*t)) ^ 2 ≤ q ^ 2 * lengthSq (A+B-C-D) := by
  have hw := adjoint_unitary (hopf_su2 tilt_unit t)
  simp [connects,vertex,cancel_dagger hw] at hA hB hC hD
  exact rectangle_gap hp ht hA hB hC hD

theorem second_edge (hp : 0 < t) (ht : t < Real.pi / 2) (r : Bool)
    (hA : connects q A (vertex t false r) (vertex t true r))
    (hB : connects q B (vertex t true r) (vertex t true (!r)))
    (hC : connects q C (vertex t false (!r)) (vertex t true (!r)))
    (hD : connects q D (vertex t false r) (vertex t false (!r))) :
    (24 / 25 * t * Real.sin (2*t)) ^ 2 ≤ q ^ 2 * lengthSq (A+B-C-D) := by
  cases r
  · exact base_edges hp ht hA hB hC hD
  · have h := base_edges hp ht hC (reverse_link hB) hA (reverse_link hD)
    rw [show C + -B - A - -D = -(A+B-C-D) by abel,lengthSq_neg] at h
    exact h

theorem oriented_edges (hp : 0 < t) (ht : t < Real.pi / 2) (p r : Bool)
    (hA : connects q A (vertex t p r) (vertex t (!p) r))
    (hB : connects q B (vertex t (!p) r) (vertex t (!p) (!r)))
    (hC : connects q C (vertex t p (!r)) (vertex t (!p) (!r)))
    (hD : connects q D (vertex t p r) (vertex t p (!r))) :
    (24 / 25 * t * Real.sin (2*t)) ^ 2 ≤ q ^ 2 * lengthSq (A+B-C-D) := by
  cases p
  · exact second_edge hp ht r hA hB hC hD
  · have h := second_edge hp ht r (reverse_link hA) hD (reverse_link hC) hB
    rw [show -A + D - -C - B = -(A+B-C-D) by abel,lengthSq_neg] at h
    exact h

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {a b : Fin 3}

def side (i : Fin 3) (x : Sites n) : Bool := decide (x i ≠ 0)

theorem side_other (h : a ≠ b) (x : Sites n) : side a (after b x) = side a x := by
  simp [side,after,h]

theorem vertex_at (t : ℝ) (a b : Fin 3) (x : Sites n) :
    (plateGauge a b t).val x = vertex t (side a x) (side b x) := by
  by_cases ha : x a = 0 <;> by_cases hb : x b = 0 <;>
    simp [plateGauge,corners,vertex,side,ha,hb]

theorem edge_gap (hab : a ≠ b) (hp : 0 < t) (ht : t < Real.pi / 2)
    {P : Potential n} (hl : Lifts q (plateGauge a b t) 0 P)
    {x : Sites n} (ha : side a (after a x) = !side a x)
    (hb : side b (after b x) = !side b x) :
    (24 / 25 * t * Real.sin (2*t)) ^ 2 ≤ q ^ 2 * lengthSq (curl P a b x) := by
  let g : Gauge n := plateGauge a b t
  have he (i : Fin 3) (y : Sites n) : connects q (P i y) (g.val y) (g.val (after i y)) := by
    simpa only [connects,g,nonAbelianGaugeTransform,project,Pi.zero_apply,link_zero,Matrix.mul_one]
      using congrFun (congrFun hl i) y
  have h₁ := he a x
  have h₂ := he b (after a x)
  have h₃ := he a (after b x)
  have h₄ := he b x
  rw [SeedCore.L3_LatticeHodge.after_comm a b x] at h₃
  have hba : side b (after b (after a x)) = !side b x := by
    rw [SeedCore.L3_LatticeHodge.after_comm b a,side_other (Ne.symm hab),hb]
  simp only [g,vertex_at,side_other hab,side_other (Ne.symm hab),ha,hb,hba] at h₁ h₂ h₃ h₄
  exact oriented_edges hp ht _ _ h₁ h₂ h₃ h₄

end SeedCore.V5.BchA

import SeedCore.V5.LiePotential.BchAResonance
import SeedCore.V5.LiePotential.BchACut

/-!
# Zamknięcie rzeczywistej rotacji po dowolnej zmianie ram

Rozpatrujemy wyłącznie gradienty wartości P,Q,R,S w wierzchołkach
o przemiennych końcach każdej krawędzi. Ich łącza są czystym cechowaniem.
Podniesienia po zmianie ram mogą korzystać z niezależnych gałęzi.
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

open SeedCore.V5.B1Restrict (algebra_centralizer axis)
variable {q : ℝ} {G H K L U V W : Mat2}

theorem link_neg_eq (q : ℝ) (A : Color) : link q (-A) = (link q A)ᴴ := by
  rw [link,link,← Matrix.exp_conjTranspose,conjTranspose_smul,herm,Complex.star_def,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_smul,Submodule.coe_neg,smul_neg]

theorem common_zero (hu : IsSU2Mat U) (hne : ¬ Commute U V) {X : Color}
    (huX : Commute X.val U) (hvX : Commute X.val V) : X = 0 := by
  have hn : U ≠ 1 := fun e => hne (e.symm ▸ Commute.one_left V)
  have hm : U ≠ -1 := fun e => hne (e.symm ▸ (Commute.one_left V).neg_left)
  obtain ⟨u,h,t,ht,rfl⟩ := noncentral_hopf hu hn hm
  rw [commute_hopf_iff h ht] at huX
  have he := (algebra_centralizer h X.property).mp huX
  by_cases hz : (axis u X.val : ℂ) = 0
  · apply Subtype.ext
    rw [he,hz,zero_smul]
    rfl
  have hc := hvX.eq
  rw [he,Matrix.smul_mul,Matrix.mul_smul,smul_right_inj hz] at hc
  exact (hne ((commute_hopf_iff h ht V).mpr (Commute.symm hc)).symm).elim

def ClosedSquare (q : ℝ) (G H K L : Mat2) : Prop :=
  ∀ P Q R S : Color, Commute P.val Q.val → Commute P.val R.val →
    Commute Q.val S.val → Commute R.val S.val →
    ∃ A B C D : Color, A + B = C + D ∧
      link q A = G * link q (Q-P) * Hᴴ ∧ link q B = H * link q (S-Q) * Lᴴ ∧
      link q C = K * link q (S-R) * Lᴴ ∧ link q D = G * link q (R-P) * Kᴴ

theorem flip_horizontal (h : ClosedSquare q G H K L) : ClosedSquare q H G L K := by
  intro P Q R S hpq hpr hqs hrs
  obtain ⟨A,B,C,D,he,hA,hB,hC,hD⟩ := h Q P S R hpq.symm hqs hpr hrs.symm
  refine ⟨-A,D,-C,B,?_,?_,hD,?_,hB⟩
  · rw [show B = C+D-A from eq_sub_of_add_eq' he]
    abel
  · rw [link_neg_eq,hA,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ← link_neg_eq,neg_sub,← Matrix.mul_assoc]
  · rw [link_neg_eq,hC,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      ← link_neg_eq,neg_sub,← Matrix.mul_assoc]

theorem choose_endpoint (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H)
    (hu : IsSU2Mat U) : ∃ A, G * link q A * Hᴴ = U := by
  obtain ⟨A,hA⟩ := link_surjective hq (su2_mul (su2_mul (su2_dagger hg) hu) hh)
  exact ⟨A,by rw [hA,undo_endpoint hg hh]⟩

theorem opposite_product (q : ℝ) (G L : Mat2) (hh : IsSU2Mat H) (Q : Color) :
    G * link q Q * Hᴴ * (H * link q (-Q) * Lᴴ) = G * Lᴴ := by
  rw [link_neg_eq,conjugate_product (adjoint_unitary hh),(link_su2 q Q).2.1,Matrix.mul_one]

/-- Obie drogi zaczynają się i kończą w polu węzłowym zero. Na pierwszej
można narzucić dowolne U, na drugiej dowolny pierwiastek W różnicy ram. -/
theorem diagonal_test (hq : q ≠ 0) (hg : IsSU2Mat G) (hh : IsSU2Mat H) (hk : IsSU2Mat K)
    (h : ClosedSquare q G H K L) (hu : IsSU2Mat U) (hw : IsSU2Mat W)
    (hs : W * W = G * Lᴴ) :
    ∃ A B C D : Color, A+B = C+D ∧ link q A = U ∧ U * link q B = G * Lᴴ ∧
      link q C = W ∧ link q D = W := by
  obtain ⟨Q,hQ⟩ := choose_endpoint hq hg hh hu
  obtain ⟨R,hR⟩ := choose_endpoint hq hg hk hw
  obtain ⟨A,B,C,D,he,hA,hB,hC,hD⟩ := h 0 Q R 0 (Commute.zero_left _) (Commute.zero_left _)
    (Commute.zero_right _) (Commute.zero_right _)
  simp only [sub_zero,zero_sub,hQ,hR] at hA hB hC hD
  refine ⟨A,B,C,D,he,hA,?_,?_,hD⟩
  · rw [hB,← hQ,opposite_product q G L hh]
  · have hc : W * link q C = W * W := by rw [hC,hs,← hR,opposite_product q G L hk]
    have hc' := congrArg (fun M => Wᴴ * M) hc
    simpa only [← Matrix.mul_assoc,hw.1,Matrix.one_mul] using hc'

end SeedCore.V5.BchA

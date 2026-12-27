import SeedCore.V5.LiePotential.BchACentral
import SeedCore.V5.LiePotential.BchARadial

/-!
# Odwracalne podniesienia pojedynczego cechowania

Dla q ≠ 0 różnowartościowe podniesienie istnieje dokładnie wtedy,
gdy różnice sąsiednich ram należą do centrum. Wtedy istnieje nawet
bijekcja działająca oddzielnie na każdym łączu. Nie zakładamy ciągłości.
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

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {q : ℝ} {g : Gauge n}

def rotation {G : Mat2} (h : IsUnitaryMat G) : Color ≃ Color where
  toFun := adjMap h
  invFun := adjMap (isUnitaryMat_conjTranspose h)
  left_inv := adj_inverse h
  right_inv := by
    intro A
    apply Subtype.ext
    change G * (Gᴴ * A.val * Gᴴᴴ) * Gᴴ = A.val
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G, h.2,
      Matrix.one_mul, Matrix.mul_assoc, h.2, Matrix.mul_one]

def onLinks (T : Fin 3 → Sites n → Color ≃ Color) : Potential n ≃ Potential n where
  toFun A i x := T i x (A i x)
  invFun B i x := (T i x).symm (B i x)
  left_inv A := funext fun i => funext fun x => (T i x).symm_apply_apply (A i x)
  right_inv B := funext fun i => funext fun x => (T i x).apply_symm_apply (B i x)

theorem central_bijection (hq : q ≠ 0) (hc : CentralJumps g) :
    ∃ F : Potential n ≃ Potential n, (∀ A, Lifts q g A (F A)) ∧
      ∀ A i x, n i = 1 → F A i x = adjMap (g.unitary 0) (A i x) := by
  classical
  obtain ⟨S,hS⟩ := sign_bijection hq
  let R := rotation (g.unitary 0)
  let T := fun i x => if jump g i x = 1 then R else R.trans S
  refine ⟨onLinks T,?_,?_⟩
  · intro A
    funext i x
    change link q (T i x (A i x)) = g.val x * link q (A i x) * (g.val (after i x))ᴴ
    have hr : link q (R (A i x)) = g.val 0 * link q (A i x) * (g.val 0)ᴴ :=
      link_conjugate (g.unitary 0) q (A i x)
    rw [central_product hc]
    by_cases h : jump g i x = 1
    · simp only [T,ite_eq_left h,hr,h,Matrix.mul_one]
    rw [show T i x = R.trans S from ite_eq_right h, Equiv.trans_apply,hS,hr,
      (hc i x).resolve_left h,Matrix.mul_neg,Matrix.mul_one]
  · intro A i x hi
    have he : jump g i x = 1 := by rw [jump,collapsed hi,(g.unitary x).2]
    change T i x (A i x) = _
    rw [show T i x = R from ite_eq_left he]
    rfl

theorem bijection_iff (hq : q ≠ 0) (g : Gauge n) :
    (∃ F : Potential n ≃ Potential n, ∀ A, Lifts q g A (F A)) ↔ CentralJumps g := by
  constructor
  · rintro ⟨F,hF⟩
    exact injective_requires_central hq g F F.injective hF
  · intro hc
    obtain ⟨F,hF,_⟩ := central_bijection hq hc
    exact ⟨F,hF⟩

theorem constant_bijection (q : ℝ) (g : Gauge n) (hg : ∀ x, g.val x = g.val 0) :
    ∃ F : Potential n ≃ Potential n, Continuous F ∧
      ∀ A, Lifts q g A (F A) ∧ energy (F A) = energy A := by
  let T := adjMap (g.unitary 0)
  let F : Potential n ≃ Potential n := onLinks (fun _ _ => rotation (g.unitary 0))
  refine ⟨F,?_,fun A => ⟨?_,?_⟩⟩
  · exact continuous_pi fun i => continuous_pi fun x =>
      T.continuous.comp ((continuous_apply x).comp (continuous_apply i))
  · funext i x
    change link q (adj (g.unitary 0) (A i x)) = g.val x * link q (A i x) * (g.val (after i x))ᴴ
    rw [link_conjugate, hg x, hg (after i x)]
  · have hc (i j : Fin 3) (x : Sites n) : curl (F A) i j x = adj (g.unitary 0) (curl A i j x) := by
      change curl (F A) i j x = T (curl A i j x)
      rw [curl, curl, map_sub, map_sub, map_add]
      rfl
    simp only [energy, hc, adj, trPair_conjugate (g.unitary 0)]

end SeedCore.V5.BchA

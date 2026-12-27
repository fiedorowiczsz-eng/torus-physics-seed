import SeedCore.V5.Zeeman.B7Reversal

/-!
For the JR Hamiltonian as written in the core, complex conjugation
reverses the sign of i and the Higgs block reverses sign as well. The
symmetry therefore persists for arbitrary real chiral Yukawa coupling.
-/
set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace ContDiff Topology Matrix
open Filter SID_Canonical.Act0_UnifiedPrimitives
open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_CurvedJRAndLandauG2
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)

namespace SeedCore.V5.B7Reversal
variable {n : Fin 3 → ℕ}

def reflect (u : DoubletField n) : DoubletField n :=
  fun x i => (reversePair (fun j => (u x j).1) i,reversePair (fun j => (u x j).2) i)

theorem twice (u : DoubletField n) : reflect (reflect u) = u := by
  funext x i
  exact Prod.ext (congrFun (rev_twice (fun j => (u x j).1)) i)
    (congrFun (rev_twice (fun j => (u x j).2)) i)

theorem reflect_zero : reflect (0 : DoubletField n) = 0 := by
  funext x i
  fin_cases i <;> simp [reflect,reversePair,kramersAntipode]

theorem reflect_injective : Function.Injective (reflect (n := n)) :=
  Function.LeftInverse.injective twice

theorem reflect_ne {u : DoubletField n} (hu : u ≠ 0) : reflect u ≠ 0 :=
  fun h => hu (reflect_injective (h.trans reflect_zero.symm))

theorem reflect_smul (c : ℂ) (u : DoubletField n) : reflect (c • u) = star c • reflect u := by
  funext x i
  exact Prod.ext (congrFun (rev_scalar c (fun j => (u x j).1)) i)
    (congrFun (rev_scalar c (fun j => (u x j).2)) i)

theorem reflect_inner (u v : DoubletField n) (x : Sites n) :
    jrInner (reflect u x) (reflect v x) = star (jrInner (u x) (v x)) := by
  simp [jrInner,Fin.sum_univ_two,reflect,reversePair,diracInner,pairInner,kramersAntipode]
  ring

theorem scalar_iso (c : ℂ) (A : Mat2) (u : Weyl) :
    isoActPair (c • A) u = c • isoActPair A u := by
  funext i
  apply Prod.ext <;> simp [isoActPair,mul_add,mul_assoc]

theorem neg_iso (A : Mat2) (u : Weyl) : isoActPair (-A) u = -isoActPair A u := by
  simpa using scalar_iso (-1) A u

def phaseLinks (U : NonAbelianLinks n 2) (D : LinkArray n) (B : ℝ) : NonAbelianLinks n 2 :=
  fun a x => rot (B * D a x) • U a x

theorem phaseLinks_zero (U : NonAbelianLinks n 2) (D : LinkArray n) : phaseLinks U D 0 = U := by
  funext a x
  simp [phaseLinks,rot]

theorem phase_twist {U : NonAbelianLinks n 2} (hU : ∀ a x, twist (U a x) = U a x)
    (D : LinkArray n) (B : ℝ) :
    twistLinks (phaseLinks U D B) = phaseLinks U D (-B) := by
  funext a x
  change twist (rot (B * D a x) • U a x) = rot (-B * D a x) • U a x
  rw [twist_scalar,hU a x,SeedAlternatives.rot_reverse,neg_mul]

variable [∀ a, NeZero (n a)]

def block (s m r : ℝ) (c : ℂ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (v w : Sites n → Weyl) (x : Sites n) : Weyl :=
  jrWeylKin s U v x + (m : ℂ) • w x + ((r / 2 : ℝ) : ℂ) • jrWilsonLap U w x +
    c • isoActPair (Φ x) (w x)

theorem rev_block (s m r : ℝ) (c : ℂ) (hc : star c = -c) (U : NonAbelianLinks n 2)
    (Φ : Sites n → Mat2) (hΦ : ∀ x, twist (Φ x) = -Φ x)
    (v w : Sites n → Weyl) (x : Sites n) :
    reversePair (block s m r c U Φ v w x) =
    block s m r c (twistLinks U) Φ (swapW v) (swapW w) x := by
  simp only [block,rev_add,rev_kin,rev_scalar,rev_lap,rev_iso,hΦ,hc,neg_iso,neg_smul,
    smul_neg,neg_neg]
  simp [swapW]

theorem reflected (m r gY : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2)
    (hΦ : ∀ x, twist (Φ x) = -Φ x) (u : DoubletField n) :
    reflect (jrDiracH m r gY U Φ u) = jrDiracH m r gY (twistLinks U) Φ (reflect u) := by
  let v : Sites n → Weyl := fun x j => (u x j).1
  let w : Sites n → Weyl := fun x j => (u x j).2
  funext x i
  exact Prod.ext (congrFun (rev_block 1 m r (-(gY : ℂ) * Complex.I)
      (by simp [mul_comm]) U Φ hΦ v w x) i)
    (congrFun (rev_block (-1) m r ((gY : ℂ) * Complex.I)
      (by simp [mul_comm]) U Φ hΦ w v x) i)

theorem phase_reflected (m r gY : ℝ) {U : NonAbelianLinks n 2}
    (hU : ∀ a x, twist (U a x) = U a x)
    {Φ : Sites n → Mat2} (hΦ : ∀ x, (Φ x)ᴴ = Φ x) (ht : ∀ x, (Φ x).trace = 0)
    (D : LinkArray n) (B : ℝ) (u : DoubletField n) :
    reflect (jrDiracH m r gY (phaseLinks U D B) Φ u) =
    jrDiracH m r gY (phaseLinks U D (-B)) Φ (reflect u) := by
  rw [reflected m r gY _ Φ (fun x => twist_higgs (hΦ x) (ht x)),phase_twist hU]

omit [∀ a, NeZero (n a)] in
theorem weighted (w : LinkArray n) {U : NonAbelianLinks n 2} (hU : ∀ a x, IsSU2Mat (U a x)) :
    ∀ a x, twist (weightedLinks w U a x) = weightedLinks w U a x := by
  intro a x
  rw [weightedLinks,twist_scalar,twist_unit (hU a x),Complex.star_def,Complex.conj_ofReal]

end SeedCore.V5.B7Reversal

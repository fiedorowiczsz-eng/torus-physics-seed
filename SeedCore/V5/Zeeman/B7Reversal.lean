import SeedCore.L5_CurvedJRAndLandauG2
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
The product of spin and isospin reversals squares to +1. It fixes SU(2)
parallel transport, reverses a traceless Hermitian Higgs and conjugates
the external scalar phases. This property is stronger for a *simple* level
than the vanishing of the first-order kinetic matrix element alone.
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

abbrev Weyl := Fin 2 → SeedPair

def twist (M : Mat2) := M.adjugateᴴ

theorem twist_unit {M : Mat2} (h : IsSU2Mat M) : twist M = M := by
  have ha : M.adjugate = Mᴴ := by
    calc
      M.adjugate = M.adjugate * (M * Mᴴ) := by rw [h.2.1, mul_one]
      _ = Mᴴ := by rw [← mul_assoc,Matrix.adjugate_mul,h.2.2,one_smul,one_mul]
  rw [twist,ha,Matrix.conjTranspose_conjTranspose]

theorem twist_higgs {M : Mat2} (hh : Mᴴ = M) (ht : M.trace = 0) : twist M = -M := by
  have he : M.adjugate = -M := by
    rw [Matrix.trace_fin_two] at ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> linear_combination ht
  rw [twist,he,Matrix.conjTranspose_neg,hh]

theorem twist_scalar (c : ℂ) (M : Mat2) : twist (c • M) = star c • twist M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twist,Matrix.adjugate_fin_two,Matrix.conjTranspose_apply]

theorem twist_star (M : Mat2) : twist Mᴴ = (twist M)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twist,Matrix.adjugate_fin_two,Matrix.conjTranspose_apply]

def reversePair (v : Weyl) : Weyl := ![-kramersAntipode (v 1),kramersAntipode (v 0)]

theorem rev_add (v w : Weyl) : reversePair (v+w) = reversePair v + reversePair w := by
  funext i
  fin_cases i <;> simp [reversePair,kramers_add,add_comm]

theorem rev_sub (v w : Weyl) : reversePair (v-w) = reversePair v - reversePair w := by
  funext i
  fin_cases i <;> simp [reversePair,kramers_sub,neg_sub]
  abel

theorem rev_scalar (c : ℂ) (v : Weyl) :
    reversePair (c • v) = star c • reversePair v := by
  funext i
  fin_cases i <;> simp [reversePair,kramers_smul]

theorem rev_twice (v : Weyl) : reversePair (reversePair v) = v := by
  funext i
  fin_cases i <;> simp [reversePair,kramers_neg,kramers_twice]

theorem rev_pauli (a : Fin 3) (v : Weyl) :
    reversePair (fun i => pauli a (v i)) = -(fun i => pauli a (reversePair v i)) := by
  funext i
  fin_cases i <;> simp [reversePair,pauli_kramers,pauli_neg]

theorem rev_iso (M : Mat2) (v : Weyl) :
    reversePair (isoActPair M v) = isoActPair (twist M) (reversePair v) := by
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [reversePair,kramersAntipode,isoActPair,twist,
    Matrix.adjugate_fin_two,Matrix.conjTranspose_apply,Fin.sum_univ_two] <;> ring

def twistLinks (U : NonAbelianLinks n 2) : NonAbelianLinks n 2 := fun a x => twist (U a x)
def swapW (ψ : Sites n → Weyl) : Sites n → Weyl := fun x => reversePair (ψ x)

variable [∀ a, NeZero (n a)]

theorem rev_cov (U : NonAbelianLinks n 2) (a : Fin 3) (ψ : Sites n → Weyl) (x : Sites n) :
    reversePair (jrCovDiff U a ψ x) = jrCovDiff (twistLinks U) a (swapW ψ) x := by
  change reversePair ((1/2:ℂ) • (isoActPair (U a x) (ψ (after a x)) -
    isoActPair (U a (before a x))ᴴ (ψ (before a x)))) = _
  rw [rev_scalar,rev_sub,rev_iso,rev_iso,twist_star]
  norm_num
  rfl

theorem rev_lap (U : NonAbelianLinks n 2) (ψ : Sites n → Weyl) (x : Sites n) :
    reversePair (jrWilsonLap U ψ x) = jrWilsonLap (twistLinks U) (swapW ψ) x := by
  let L (a : Fin 3) : Weyl := (2 : ℂ) • ψ x - isoActPair (U a x) (ψ (after a x)) -
    isoActPair (U a (before a x))ᴴ (ψ (before a x))
  have hl : jrWilsonLap U ψ x = L 0 + L 1 + L 2 := by
    funext i
    simp only [jrWilsonLap,Fin.sum_univ_three]
    rfl
  rw [hl,rev_add,rev_add]
  simp only [L,rev_sub,rev_iso,rev_scalar,twist_star]
  norm_num
  funext i
  rw [jrWilsonLap,Fin.sum_univ_three]
  rfl

theorem rev_kin (s : ℝ) (U : NonAbelianLinks n 2) (ψ : Sites n → Weyl) (x : Sites n) :
    reversePair (jrWeylKin s U ψ x) = jrWeylKin s (twistLinks U) (swapW ψ) x := by
  let K (a : Fin 3) : Weyl :=
    (-(s:ℂ) * Complex.I) • (fun i => pauli a (jrCovDiff U a ψ x i))
  have hk : jrWeylKin s U ψ x = K 0 + K 1 + K 2 := by
    funext i
    simp only [jrWeylKin,Fin.sum_univ_three]
    rfl
  rw [hk,rev_add,rev_add]
  simp only [K,rev_scalar,rev_pauli,rev_cov]
  have h : star (-(s:ℂ) * Complex.I) = -(-(s:ℂ) * Complex.I) := by simp [mul_comm]
  simp only [h,neg_smul,smul_neg,neg_neg]
  funext i
  rw [jrWeylKin,Fin.sum_univ_three]
  rfl

end SeedCore.V5.B7Reversal

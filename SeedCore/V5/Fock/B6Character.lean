import SeedCore.V5.Hydrogen.B6SpinStructure
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Ring.GeomSum

/-!
Derive the character recurrence from the actual symmetric-power
representation. The Hermitian matrix diagonalized below is −i times
the traceless part, so the scalar cases need no separate convention.
-/
set_option autoImplicit false
noncomputable section
namespace SeedCore.V5.B6Sphere
open SeedCore.V5.B6Spin SeedCore.L5_SO4Spin Matrix
open Complex (I)

def rho (k : ℕ) (g : SU2) : Spin k := (spinRep k g).val

@[simp] theorem rho_one (k : ℕ) : rho k 1 = 1 := by rw [rho,map_one]; rfl

theorem rho_mul (k : ℕ) (g h : SU2) : rho k (g*h) = rho k g * rho k h := by
  rw [rho,map_mul]; rfl

theorem rho_inv (k : ℕ) (g : SU2) : rho k g⁻¹ = (rho k g)ᴴ := by
  rw [rho,map_inv]; rfl

theorem rho_unitary (k : ℕ) (g : SU2) : (rho k g)ᴴ * rho k g = 1 :=
  (spinRep k g).property.1

theorem rho_unitary' (k : ℕ) (g : SU2) : rho k g * (rho k g)ᴴ = 1 :=
  (spinRep k g).property.2

theorem diagonalize (g : SU2) :
    ∃ (U : ↥(unitaryGroup (Fin 2) ℂ)) (d : Fin 2 → ℂ),
      g.val = U.val * diagonal d * U.valᴴ ∧ d 0 * d 1 = 1 := by
  let H := (-I) • (suPart g).val
  have hh : H.IsHermitian := by
    change Hᴴ = H
    rw [show H = _ from rfl,conjTranspose_smul,(suPart g).property.1]
    simp [H]
  let U := hh.eigenvectorUnitary
  let d : Fin 2 → ℂ := RCLike.ofReal ∘ hh.eigenvalues
  let a := (scalarPart g : ℂ)
  have he : H = U.val * diagonal d * U.valᴴ := hh.spectral_theorem
  have hd : diagonal (fun i => a + I * d i) = a • (1 : Spin 1) + I • diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [h,Matrix.smul_apply]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  have hm : g.val = U.val * diagonal (fun i => a + I * d i) * U.valᴴ := by
    rw [hd,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,mul_one,
      Matrix.smul_mul,Matrix.smul_mul,hu,← he]
    rw [show I • H = (suPart g).val by simp [H,smul_smul]]
    rw [suDecompose g]
    exact congrArg (· + (suPart g).val) (Complex.coe_smul _ _).symm
  refine ⟨U,_,hm,?_⟩
  have ht := (mem_specialUnitaryGroup_iff.mp g.property).2
  rw [hm,det_mul,det_mul,det_diagonal,Fin.prod_univ_two,mul_comm _ (U.valᴴ.det),
    ← mul_assoc,← det_mul,show U.valᴴ * U.val = 1 from U.property.1,det_one,one_mul] at ht
  exact ht

def charSum (k : ℕ) (a b : ℂ) := ∑ i ∈ Finset.range (k+1), b^i * a^(k-i)

theorem charSum_step (k : ℕ) (a b : ℂ) :
    charSum (k+1) a b = b^(k+1) + a * charSum k a b :=
  geom_sum₂_succ_eq b a

theorem charSum_rec (k : ℕ) {a b : ℂ} (h : a*b = 1) :
    charSum (k+2) a b = (a+b)*charSum (k+1) a b - charSum k a b := by
  rw [charSum_step, charSum_step, pow_succ b (k+1)]
  linear_combination -(charSum k a b) * h

theorem charSum_eq (U : ↥(unitaryGroup (Fin 2) ℂ)) (d : Fin 2 → ℂ) (k : ℕ) :
    trace (symPower k (U.val * diagonal d * U.valᴴ)) = charSum k (d 0) (d 1) := by
  have hd : symPower k (diagonal d) = diagonal
      (fun r : Fin (k+1) => d 1 ^ r.val * d 0 ^ (k-r.val)) := by
    apply coherent_ext_matrix
    intro v
    rw [symPower_coherent]
    funext r
    simp [coherent,mulVec_diagonal,mul_pow]
    ring
  rw [symPower_mul,symPower_mul,Matrix.trace_mul_cycle,← symPower_mul,
    show U.valᴴ * U.val = 1 from U.property.1,symPower_one,one_mul,hd,trace_diagonal,
    charSum,Finset.sum_range]

def character (k : ℕ) (g : SU2) := trace (rho k g)

theorem char_zero (g : SU2) : character 0 g = 1 := by
  simp [character,rho,spinRep_ground,trace_one]

theorem char_one (g : SU2) : character 1 g = ((2 * scalarPart g : ℝ) : ℂ) := by
  rw [character,rho,spinRep_fundamental,suTrace]

theorem char_rec (k : ℕ) (g : SU2) :
    character (k+2) g = character 1 g * character (k+1) g - character k g := by
  obtain ⟨U,d,hu,hd⟩ := diagonalize g
  have he (n : ℕ) : character n g = charSum n (d 0) (d 1) := by
    rw [character,rho,spinRep_val,hu,charSum_eq]
  rw [he,he 1,he,he,charSum_rec k hd]
  simp [charSum,Finset.sum_range_succ,add_comm]

end SeedCore.V5.B6Sphere

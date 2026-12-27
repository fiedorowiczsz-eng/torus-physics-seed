import SeedCore.V5.YangMills.B1RestrictWilson
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Regularność działań zależnych od śladu plakietki

Kontrola klasy Cᵏ dotyczy całej przestrzeni macierzy zespolonych z normą
współrzędnych, bez ograniczania zmiennych do podrozmaitości SU(2).
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_HopfEmbedding
open Matrix


open scoped Matrix.Norms.Elementwise

variable {n : Fin 3 → ℕ} {k : ℕ}

def matrixSmooth (k : ℕ) (H : NonAbelianLinks n 2 → Mat2) : Prop :=
  ∀ i j, ContDiff ℝ k (fun U => H U i j)

theorem matrixSmooth.read (k : ℕ) (a : Fin 3) (x : Sites n) :
    matrixSmooth k (fun U => U a x) := by
  intro i j
  let L : NonAbelianLinks n 2 →ₗ[ℝ] ℂ :=
    { toFun := fun U => U a x i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

theorem matrixSmooth.mul {A B : NonAbelianLinks n 2 → Mat2}
    (hA : matrixSmooth k A) (hB : matrixSmooth k B) :
    matrixSmooth k (fun U => A U * B U) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

theorem matrixSmooth.adjoint {A : NonAbelianLinks n 2 → Mat2}
    (hA : matrixSmooth k A) : matrixSmooth k (fun U => (A U)ᴴ) := by
  intro i j
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hA j i)

variable [∀ a, NeZero (n a)]

theorem face_smooth (k : ℕ) (a b : Fin 3) (x : Sites n) :
    ContDiff ℝ k (fun U : NonAbelianLinks n 2 => wilsonPlaquetteAction U a b x) := by
  have hp : matrixSmooth k (fun U => plaquette U a b x) :=
    (((matrixSmooth.read k a x).mul (matrixSmooth.read k b (after a x))).mul
      (matrixSmooth.read k a (after b x)).adjoint).mul (matrixSmooth.read k b x).adjoint
  simp only [wilsonPlaquetteAction, wilsonActionMat, Matrix.trace_fin_two]
  exact contDiff_const.sub (Complex.reCLM.contDiff.comp ((hp 0 0).add (hp 1 1)))

theorem action_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (q : ℝ) :
    ContDiff ℝ k (fun U : NonAbelianLinks n 2 =>
      faceSum (fun a b x => f (wilsonPlaquetteAction U a b x)) / (4 * q ^ 2)) := by
  unfold faceSum
  refine ContDiff.div_const ?_ _
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun x _ => ?_
  exact hf.comp (face_smooth k a b x)

theorem wilson_smooth (k : ℕ) (q : ℝ) :
    ContDiff ℝ k (wilsonEnergy (n := n) q) :=
  action_smooth (k := k) (f := id) contDiff_id q

end SeedCore.V5.B1Restrict

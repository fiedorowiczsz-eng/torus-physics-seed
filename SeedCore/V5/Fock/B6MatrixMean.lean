import SeedCore.V5.Fock.B6SphereFrame
import SeedCore.V5.Fock.B6Character
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Equivariant integrals of the actual finite-dimensional matrices. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin


theorem scalar_of_commutes {k : ℕ} (T : Spin k)
    (h : ∀ g : SU2, T * rho k g = rho k g * T) :
    ∃ c : ℂ, T = c • (1 : Spin k) := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T.mulVecLin
  have hw : ∀ g : SU2, ∀ v, v ∈ Module.End.eigenspace T.mulVecLin c →
      rho k g *ᵥ v ∈ Module.End.eigenspace T.mulVecLin c := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change T *ᵥ v = c • v at hv
    change T *ᵥ (rho k g *ᵥ v) = c • _
    rw [mulVec_mulVec,h,← mulVec_mulVec,hv,mulVec_smul]
  have ht := (B6Spin.spinRep_irreducible k _ hw).resolve_left hc
  refine ⟨c,Matrix.mulVec_injective (funext fun v => ?_)⟩
  have hv : v ∈ Module.End.eigenspace T.mulVecLin c := by rw [ht]; exact Submodule.mem_top
  rw [Matrix.smul_mulVec,one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp hv

def weight (k : ℕ) (u : S) : Spin k := rho k (pt.symm u)

theorem weight_cont (k : ℕ) : Continuous (weight k) :=
  continuous_subtypeVal.comp ((B6Spin.continuous_spinRep k).comp pt.symm.continuous)

theorem weight_entry (k : ℕ) (i j : Fin (k+1)) :
    Continuous (fun u => weight k u i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp (weight_cont k))

theorem weight_base (k : ℕ) : weight k base = 1 := by
  rw [weight,base,pt.symm_apply_apply,rho_one]

theorem weight_move (k : ℕ) (g h : SU2) (u : S) :
    weight k (move g h u) = rho k g * weight k u * (rho k h)ᴴ := by
  rw [weight,move_frame,rho_mul,rho_mul,rho_inv]; rfl

theorem scalar_integrable {f : S → ℂ} (hf : Continuous f) : Integrable f surface :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bounded_integrable {w f : S → ℂ} (hw : Integrable w surface) (hf : Continuous f) :
    Integrable (fun x => w x * f x) surface := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hw.mul_bdd hf.aestronglyMeasurable (ae_of_all _ (fun x => hC x (mem_univ _)))

variable {k : ℕ}

def SummableEntries (F : S → Spin k) : Prop := ∀ i j, Integrable (fun x => F x i j) surface
def mean (F : S → Spin k) : Spin k := .of fun i j => ∫ x, F x i j ∂surface

theorem mean_move (g h : SU2) (F : S → Spin k) :
    mean (fun u => F (move g h u)) = mean F := by
  ext i j
  exact integral_move g h fun u => F u i j

theorem mean_left (A : Spin k) {F : S → Spin k} (h : SummableEntries F) :
    mean (fun u => A * F u) = A * mean F := by
  ext i j
  simp only [mean,Matrix.of_apply,Matrix.mul_apply]
  rw [integral_finsetSum _ (fun l _ => (h l j).const_mul (A i l))]
  simp_rw [integral_const_mul]

theorem mean_right {F : S → Spin k} (h : SummableEntries F) (A : Spin k) :
    mean (fun u => F u * A) = mean F * A := by
  ext i j
  simp only [mean,Matrix.of_apply,Matrix.mul_apply]
  rw [integral_finsetSum _ (fun l _ => (h i l).mul_const (A l j))]
  simp_rw [integral_mul_const]

theorem mean_trace {F : S → Spin k} (h : SummableEntries F) :
    trace (mean F) = ∫ u, trace (F u) ∂surface := by
  simp only [Matrix.trace,Matrix.diag_apply,mean,Matrix.of_apply]
  rw [integral_finsetSum _ (fun l _ => h l l)]

theorem SummableEntries.left {F : S → Spin k} (h : SummableEntries F) (A : Spin k) :
    SummableEntries (fun u => A * F u) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ (fun l _ => (h l j).const_mul (A i l))

theorem mean_sandwich {F : S → Spin k} (h : SummableEntries F) (A B : Spin k) :
    mean (fun u => A * F u * B) = A * mean F * B := by
  rw [mean_right (h.left A),mean_left A h]

theorem weights_integrable (k : ℕ) {w : S → ℂ} (h : Integrable w surface) :
    SummableEntries (fun u => w u • weight k u) :=
  fun i j => bounded_integrable h (weight_entry k i j)

theorem mean_scalar {F : S → Spin k} (h : SummableEntries F)
    (hc : ∀ (g : SU2) u, F (move g g u) = rho k g * F u * (rho k g)ᴴ) :
    ∃ c : ℂ, mean F = c • (1 : Spin k) := by
  apply scalar_of_commutes
  intro g
  have he := (mean_move g g F).symm
  simp_rw [hc] at he
  rw [mean_sandwich h] at he
  calc
    _ = rho k g * mean F * (rho k g)ᴴ * rho k g := congrArg (· * rho k g) he
    _ = _ := by rw [Matrix.mul_assoc, rho_unitary,mul_one]

end SeedCore.V5.B6Sphere

import SeedCore.V5.Hydrogen.B6HilbertUnitary
import SeedCore.L5_CoulombCasimir

/-!
# B6.1. Interfejs macierzowy dla działań na powłokach

Macierze unitarne w bazie powłoki działają na blokach euklidesowych. Po
podniesieniu do ℓ² dostajemy dokładnie rozszerzenie algebraicznego działania
`L5_CoulombCasimir.block`. Nie wybieramy tutaj konkretnej grupy symetrii.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B6Hilbert

open SeedCore.L5_HydrogenLevels SeedCore.L5_CoulombCasimir
open Matrix

/-- Grupa macierzy unitarnych jednej powłoki w oryginalnym porządku bazy. -/
abbrev ShellUnitary (k : ℕ) := ↥(Matrix.unitaryGroup (PairIndex k) ℂ)

theorem shellMatrix_left_inv (k : ℕ) (U : ShellUnitary k) (v : Block k) :
    U.valᴴ.toEuclideanLin (U.val.toEuclideanLin v) = v := by
  have h : U.valᴴ * U.val = 1 := U.property.1
  change (Matrix.toLpLin 2 2 U.valᴴ ∘ₗ Matrix.toLpLin 2 2 U.val) v = v
  rw [← Matrix.toLpLin_mul_same, h, Matrix.toLpLin_one, LinearMap.id_apply]

theorem shellMatrix_right_inv (k : ℕ) (U : ShellUnitary k) (v : Block k) :
    U.val.toEuclideanLin (U.valᴴ.toEuclideanLin v) = v := by
  have h : U.val * U.valᴴ = 1 := U.property.2
  change (Matrix.toLpLin 2 2 U.val ∘ₗ Matrix.toLpLin 2 2 U.valᴴ) v = v
  rw [← Matrix.toLpLin_mul_same, h, Matrix.toLpLin_one, LinearMap.id_apply]

theorem shellMatrix_norm (k : ℕ) (U : ShellUnitary k) (v : Block k) :
    ‖U.val.toEuclideanLin v‖ = ‖v‖ := by
  have hi : inner ℂ (U.val.toEuclideanLin v) (U.val.toEuclideanLin v) = inner ℂ v v := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      shellMatrix_left_inv]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hi]

/-- Z macierzy unitarnej do izometrii zespolonej, z zachowaniem mnożenia. -/
def shellUnitaryHom (k : ℕ) : ShellUnitary k →* (Block k ≃ₗᵢ[ℂ] Block k) where
  toFun U :=
    { toLinearMap := U.val.toEuclideanLin
      invFun := U.valᴴ.toEuclideanLin
      left_inv := shellMatrix_left_inv k U
      right_inv := shellMatrix_right_inv k U
      norm_map' := shellMatrix_norm k U }
  map_one' := by
    refine LinearIsometryEquiv.ext fun x => ?_
    change Matrix.toLpLin 2 2 (1 : SeedCore.L5_SO4Shell.Op k) x = x
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  map_mul' U V := by
    refine LinearIsometryEquiv.ext fun x => ?_
    change Matrix.toLpLin 2 2 (U.val * V.val) x =
      Matrix.toLpLin 2 2 U.val (Matrix.toLpLin 2 2 V.val x)
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

@[simp] theorem shellUnitaryHom_apply (k : ℕ) (U : ShellUnitary k) (x : Block k) :
    shellUnitaryHom k U x = WithLp.toLp 2 (U.val *ᵥ x.ofLp) := rfl

/-- Podniesienie reprezentacji macierzowych dowolnego monoidu. -/
def liftMatrixRep {G : Type*} [Monoid G] (ρ : ∀ k, G →* ShellUnitary k) :
    G →* (Hilbert ≃ₗᵢ[ℂ] Hilbert) :=
  liftUnitaryRep fun k => (shellUnitaryHom k).comp (ρ k)

@[simp] theorem liftMatrixRep_apply {G : Type*} [Monoid G] (ρ : ∀ k, G →* ShellUnitary k)
    (g : G) (x : Hilbert) (k : ℕ) :
    liftMatrixRep ρ g x k = WithLp.toLp 2 ((ρ k g).val *ᵥ (x k).ofLp) := rfl

theorem liftMatrixRep_commute {G : Type*} [Monoid G] (ρ : ∀ k, G →* ShellUnitary k)
    (e : ℝ) (g : G) :
    Commute (pauliH_hilbert e) (liftMatrixRep ρ g : Hilbert →L[ℂ] Hilbert) :=
  liftUnitaryRep_commute (fun k => (shellUnitaryHom k).comp (ρ k)) e g

theorem liftMatrixRep_includeBound {G : Type*} [Monoid G] (ρ : ∀ k, G →* ShellUnitary k)
    (g : G) (v : BoundSpace) :
    liftMatrixRep ρ g (includeBound v) = includeBound (block (fun k => (ρ k g).val) v) :=
  lp.ext (funext fun _ => rfl)

/-- Wystarcza ciągłość pojedynczych elementów macierzy reprezentacji. -/
theorem liftMatrixRep_stronglyContinuous {G : Type*} [Monoid G] [TopologicalSpace G]
    (ρ : ∀ k, G →* ShellUnitary k)
    (hρ : ∀ k i j, Continuous fun g => (ρ k g).val i j) (x : Hilbert) :
    Continuous fun g => liftMatrixRep ρ g x := by
  refine liftUnitary_stronglyContinuous (fun g k => shellUnitaryHom k (ρ k g)) ?_ x
  intro k u
  change Continuous fun g => WithLp.toLp 2 ((ρ k g).val *ᵥ u.ofLp)
  apply (PiLp.continuous_toLp 2 (fun _ : PairIndex k => ℂ)).comp
  refine continuous_pi fun i => ?_
  change Continuous fun g => ∑ j : PairIndex k, (ρ k g).val i j * u j
  exact continuous_finsetSum _ fun j _ => (hρ k i j).mul continuous_const

end SeedCore.V5.B6Hilbert
end

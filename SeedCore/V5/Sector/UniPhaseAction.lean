import SeedCore.V5.Unification.UniExistence
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

namespace Flavour

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

/-- A linear symmetry of the energy and form commutes with the full
vector field, even at non-unitary configurations of the ambient extension. -/
theorem hamiltonian_symmetry (d : Model ι) (T : World n ι →L[ℝ] World n ι)
    (F : Dir n ι → Dir n ι) (onto : Function.Surjective F)
    (he : ∀ s, energy d (T s) = energy d s)
    (hf : ∀ s X Y, form d (T s) (F X) (F Y) = form d s X Y)
    (ht : ∀ s X, embedDir (T s) (F X) = T (embedDir s X))
    (s : World n ι) : speed d (T s) = T (speed d s) := by
  have aux (z : ℝ → World n ι) (Y : Dir n ι) (hi : z 0 = s)
      (hz : HasDerivAt z (embedDir s Y) 0) :
      form d (T s) (generator d (T s)) (F Y) = form d s (generator d s) Y := by
    subst s
    have hl := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz
    have hm := directional_energy d (z := T ∘ z) (Y := F Y) (t := 0)
      (hl.congr_deriv (ht (z 0) Y).symm)
    simp only [Function.comp_apply,he] at hm
    exact hm.unique (directional_energy d hz)
  have gen : generator d (T s) = F (generator d s) := by
    apply form_nondegenerate (s := T s) (d := d)
    intro V
    obtain ⟨Y,rfl⟩ := onto V
    rw [hf]
    apply aux (fun t => s + t • embedDir s Y) Y (by simp)
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const
      (embedDir s Y)).const_add s)
  rw [← realized,gen,ht,realized]

variable (p : ι → ℂ)

def action : World n ι →L[ℝ] World n ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => ((s.1.1,s.1.2.1,fun i => (p i) • s.1.2.2 i),s.2)
      map_add' := by
        intro s t
        exact Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => smul_add (p i) _ _))) rfl
      map_smul' := by
        intro r s
        exact Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => smul_comm (p i) r _))) rfl }

def tangent (X : Dir n ι) : Dir n ι := (X.1,X.2.1,fun i => p i • X.2.2 i)

def IsPhase (p : ι → ℂ) : Prop := ∀ i, star (p i) * p i = 1

omit [Fintype ι] [∀ a, NeZero (n a)] in
theorem onto_tangent (hp : IsPhase p) : Function.Surjective (tangent (n := n) p) := by
  intro X
  refine ⟨tangent (fun i => star (p i)) X,Prod.ext rfl (Prod.ext rfl ?_)⟩
  funext i
  exact (smul_smul (p i) (star (p i)) (X.2.2 i)).trans
    (by rw [mul_comm,hp i,one_smul])

end Flavour

end SeedCore.V5.Product

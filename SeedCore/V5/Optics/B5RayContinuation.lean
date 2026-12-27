import SeedCore.V5.Optics.B5RayOnInterval
import SeedCore.V5.Optics.B5RayOptical

/-!
Strengthened uniqueness statements for singular media. The positivity,
regularity and barrier estimates used in constructing the reference ray do
not restrict the competing variational curves. Estimates are consequences
for every stationary solution with the prescribed data.
-/

set_option autoImplicit false

noncomputable section

namespace SeedCore.V5.B5Ray

open Set SeedCore.L5_SharpCFLAndFermatRay SeedCore.L5_CFLInstabilityAndNonlinearFermat
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : E → ℝ} {x y : ℝ → E} {s : ℝ} {q w : E}

theorem FermatArc.unique_of_regular [CompleteSpace E] (h : FermatArc n x)
    (hn : ∀ t, ContDiffAt ℝ 2 n (x t)) (hp : ∀ t, 0 < n (x t))
    (h' : FermatArc n y) (hx : y s = x s) (hv : deriv y s = deriv x s) : y = x := by
  have hi := (fermatArc_iff_secondOrder (x := x) (q := x s) (s := s)
    hn hp (h.2.1 s)).mp ⟨rfl, rfl, h⟩
  have he := hi.unique_fermatOn isOpen_univ isPreconnected_univ (mem_univ s)
    (fun t _ => hn t) (fun t _ => hp t) (fermatOn_univ.mpr h') hx hv
  exact funext fun t => he.1 (mem_univ t)

variable [FiniteDimensional ℝ E] {ρ : ℝ → ℝ} {R : ℝ}

/-- The variational Cauchy problem has just one solution among all C¹
unit-speed stationary curves, with no restriction on the competitor's radii. -/
theorem existsUnique_fermat_of_barrier (h : ExteriorIndex ρ R) (hq : R < ‖q‖)
    (hw : ‖w‖ = 1) (hL : (ρ R * R) ^ 2 < bouguerSq ρ q w) (s : ℝ) :
    ∃! X : ℝ → E, X s = q ∧ deriv X s = w ∧ FermatArc (radial ρ) X := by
  obtain ⟨X, ⟨hx, hv, hf, he⟩, _⟩ := existsUnique_exterior_fermat h hq hw hL s
  refine ⟨X, ⟨hx, hv, hf⟩, ?_⟩
  rintro Y ⟨hy, hv', hf'⟩
  exact hf.unique_of_regular (fun t => h.at_position (he t).le)
    (fun t => h.positive _ (he t).le) hf' (hy.trans hx.symm) (hv'.trans hv.symm)

/-- In particular, stationarity determines the allowed radial region. -/
theorem FermatArc.stays_exterior (hf : FermatArc (radial ρ) x)
    (h : ExteriorIndex ρ R) (hq : R < ‖x s‖)
    (hL : (ρ R * R) ^ 2 < bouguerSq ρ (x s) (deriv x s)) (t : ℝ) :
    R < ‖x t‖ := by
  obtain ⟨X, ⟨hx, hv, hf', he⟩, _⟩ := existsUnique_exterior_fermat h hq (hf.2.1 s) hL s
  have heq := hf'.unique_of_regular (fun u => h.at_position (he u).le)
    (fun u => h.positive _ (he u).le) hf hx.symm hv.symm
  rw [heq]
  exact he t

variable {γ M : ℝ}

/-- The exterior SEED solution obtained from stationary optical time for
initial data alone, with unconditional variational uniqueness. -/
theorem optical_fermat_and_seed {q w : Plane}
    (hγ : -1 ≤ γ) (hM : 0 < M) (hq : 4 * M < ‖q‖) (hw : ‖w‖ = 1)
    (hL : 16 * (2 + γ) * M ^ 2 <
      (angular (EuclideanSpace.proj 0) (EuclideanSpace.proj 1)
        (radial (opticalProfile γ M)) q w) ^ 2) (s : ℝ) :
    ∃ X : ℝ → Plane, X s = q ∧ deriv X s = w ∧
      FermatArc (radial (opticalProfile γ M)) X ∧
      (∀ Y : ℝ → Plane, Y s = q → deriv Y s = w → FermatArc (radial (opticalProfile γ M)) Y → Y = X) ∧
      (∀ t, 4 * M < ‖X t‖) ∧ ContDiff ℝ 2 X ∧
      IsFermatSphericalRay (opticalProfile γ M) (opticalIndexRadialDeriv γ M)
        (coord 0 X) (coord 1 X) (coord 0 (deriv X)) (coord 1 (deriv X)) := by
  obtain ⟨X, ⟨hx, hv, hf, he⟩, _⟩ := global_optical_fermat hγ hM hq hw hL s
  have he' (t : ℝ) : 2 * M < ‖X t‖ := by linarith [he t]
  have hn (t : ℝ) := optical_spatial_regular hγ hM.le (he' t)
  have hp (t : ℝ) : 0 < radial (opticalProfile γ M) (X t) :=
    opticalProfile_positive hγ hM.le (he' t)
  have hi := (fermatArc_iff_secondOrder (x := X) (s := s) (q := q) hn hp hw).mp ⟨hx, hv, hf⟩
  exact ⟨X, hx, hv, hf, fun _ hy hw' hf' =>
    hf.unique_of_regular hn hp hf' (hy.trans hx.symm) (hw'.trans hv.symm),
    he, hi.contDiff_two hn hp, seed_optical_of_fermat hγ hM.le he' hf⟩

end SeedCore.V5.B5Ray

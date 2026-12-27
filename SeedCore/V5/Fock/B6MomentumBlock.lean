import SeedCore.V5.Fock.B6FockLevels

/-!
Physical momentum-space realization of a single Pauli level. This is
a complex linear isomorphism onto the exact space of pointwise solutions.
The norm is with the D weight dictated by stereographic projection.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory Matrix Set Filter
open SeedCore.V5.B6Cover SeedCore.V5.B6Fock
open scoped Real Quaternion RealInnerProductSpace Topology ComplexConjugate

namespace SeedCore.V5.B6Sphere

open SeedCore.L5_SO4Spin

open SeedCore.L5_HydrogenLevels SeedCore.V5.B6Hilbert
open scoped ENNReal

variable {k : ℕ} {a g : ℝ} {ψ : P → ℂ}

def momentumLinear (ha : 0 < a) (k : ℕ) : Block k →ₗ[ℂ] (P → ℂ) where
  toFun := momentum ha
  map_add' x y := by
    funext p
    simp only [momentum,lowerWave,image,map_add,wave_add,Pi.add_apply,smul_add]
  map_smul' c x := by
    funext p
    simp only [momentum,lowerWave,image,map_smul,wave_smul,Pi.smul_apply,RingHom.id_apply]
    rw [smul_comm c]

theorem momentum_block (ha : 0 < a) (hs : a = scale g k) :
    (LinearMap.range (momentumLinear ha k) : Set (P → ℂ)) =
      {ψ | CoulombEquation a g ψ} ∧
    Module.finrank ℂ (LinearMap.range (momentumLinear ha k)) = (k+1)^2 := by
  constructor
  · ext ψ
    change (∃ x : Block k, momentum ha x = ψ) ↔ CoulombEquation a g ψ
    rw [momentum_iff ha hs]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,hx,fun _ hy => momentum_injective ha k (hy.trans hx.symm)⟩,
      fun h => h.exists⟩
  rw [LinearMap.finrank_range_of_inj (f := momentumLinear ha k) (momentum_injective ha k)]
  exact block_finrank k

theorem momentum_completed (ha : 0 < a) (hs : a = scale g k) (x : Block k) :
    completeWave a g (momentum ha x) = image x := by
  have he : FockEquation (g/(2*a)) (image x) := by
    rw [(scale_iff ha g k).mpr hs]
    exact image_fock x
  have hp := ((full_sphere_lower_iff ha g _).mp he).2.2
  rw [completeWave, momentum, ← hp, lift_lower]

theorem momentum_rotation (ha : 0 < a) (hs : a = scale g k) (x : Block k)
    (R : B6Cover.SO4) :
    inMomentum ha R (momentum ha x) (g • ∫ q, momentum ha x q) =
      momentum ha (rotateBlock R x) := by
  change lowerWave ha (act R (completeWave a g (momentum ha x))) =
    lowerWave ha (image (rotateBlock R x))
  rw [momentum_completed ha hs,image_rotation]

theorem eigen_iff_coulomb (ha : 0 < a) (hg : 0 < g) :
    Module.End.HasEigenvalue (pauliH_hilbert ((g*π^2)^2) : Module.End ℂ Hilbert)
      ((-a^2 : ℝ) : ℂ) ↔ ∃ ψ : P → ℂ, ψ ≠ 0 ∧ CoulombEquation a g ψ := by
  rw [coulomb_levels ha, and_iff_right hg,
    pauliH_hilbert_bound_levels (by positivity)]
  have he (k : ℕ) : ((energy ((g*π^2)^2) k : ℂ) = ((-a^2 : ℝ) : ℂ)) ↔ a = scale g k := by
    rw [Complex.ofReal_inj, scale_energy, neg_inj,
      sq_eq_sq₀ (scale_positive hg k).le ha.le,eq_comm]
  simp_rw [he]

theorem repulsive (ha : 0 < a) (hg : g ≤ 0) (h : CoulombEquation a g ψ) :
    ψ = 0 := by
  by_contra hn
  exact hg.not_gt (coulomb_nonzero ha h hn).1

theorem sign_obstruction (hg : g < 0) (k : ℕ) :
    let a := scale (-g) k
    0 < a ∧
    Module.End.HasEigenvalue (pauliH_hilbert ((g*π^2)^2) : Module.End ℂ Hilbert)
      ((-a^2 : ℝ) : ℂ) ∧ ∀ ψ : P → ℂ, CoulombEquation a g ψ → ψ = 0 := by
  intro a
  have hp : 0 < a := scale_positive (neg_pos.mpr hg) k
  refine ⟨hp,?_,fun _ h => repulsive hp hg.le h⟩
  have he := pauliH_hilbert_hasEigenvalue ((-g*π^2)^2) k
  rw [scale_energy,neg_mul,neg_sq] at he
  exact he

end SeedCore.V5.B6Sphere

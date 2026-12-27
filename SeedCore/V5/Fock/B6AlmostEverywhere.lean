import SeedCore.V5.Fock.B6MomentumBlock

/-!
Momentum levels for equations satisfied almost everywhere.
Membership imposes finite weighted energy, and singles out the
same block as the pointwise problem, up to changes on null sets.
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


variable {a g : ℝ} {k : ℕ} {ψ χ : P → ℂ}

theorem coulomb_congr (he : ψ =ᵐ[volume] χ) :
    CoulombAE a g ψ ↔ CoulombAE a g χ := by
  apply eventually_congr
  filter_upwards [he] with p hp
  have hr : momentumRow ψ p =ᵐ[volume] momentumRow χ p := by
    filter_upwards [he] with q hq
    rw [momentumRow,momentumRow,hq]
  rw [CoulombAt,CoulombAt,integrable_congr hr,hp,momentumIntegral,
    momentumIntegral,integral_congr_ae hr]

theorem momentum_solves (ha : 0 < a) (hs : a = scale g k) (x : Block k) :
    CoulombEquation a g (momentum ha x) :=
  (momentum_iff ha hs).mpr ⟨x,rfl,fun _ hy => momentum_injective ha k hy⟩

theorem momentum_ae (ha : 0 < a) (hs : a = scale g k) :
    CoulombAE a g ψ ↔ ∃! x : Block k, ψ =ᵐ[volume] momentum ha x := by
  constructor
  · intro h
    obtain ⟨χ,⟨hc,he,hχ⟩,hu⟩ := CoulombAE.unique_representative ha h
    obtain ⟨x,rfl,hx⟩ := (momentum_iff ha hs).mp he
    refine ⟨x,hχ,fun y hy => hx y ?_⟩
    exact hu _ ⟨CoulombEquation.continuous ha (momentum_solves ha hs y),
      momentum_solves ha hs y,hy⟩
  rintro ⟨x,hx,_⟩
  exact (coulomb_congr hx).mpr (Eventually.of_forall (momentum_solves ha hs x))

theorem ae_classification (ha : 0 < a) (hn : ¬ ψ =ᵐ[volume] (0 : P → ℂ)) :
    CoulombAE a g ψ ↔
      0 < g ∧ ∃! k : ℕ, a = scale g k ∧ ∃! x : Block k, ψ =ᵐ[volume] momentum ha x := by
  constructor
  · intro h
    obtain ⟨χ,⟨_,he,hχ⟩,_⟩ := CoulombAE.unique_representative ha h
    have hc : χ ≠ 0 := fun hz => hn (hz ▸ hχ)
    obtain ⟨hg,k,hk,hu⟩ := coulomb_nonzero ha he hc
    exact ⟨hg,k,⟨hk,(momentum_ae ha hk).mp h⟩,fun j hj => hu j hj.1⟩
  rintro ⟨_,k,⟨hs,hx⟩,_⟩
  exact (momentum_ae ha hs).mpr hx

theorem ae_rotation (ha : 0 < a) (hs : a = scale g k) (x : Block k)
    (hx : ψ =ᵐ[volume] momentum ha x) (R : B6Cover.SO4) :
    inMomentum ha R ψ (g • ∫ q, ψ q) =ᵐ[volume] momentum ha (rotateBlock R x) := by
  rw [← momentum_rotation ha hs x]
  apply lower_congr
  apply act_congr
  apply (ae_chart ha _).mpr
  filter_upwards [hx] with p hp
  rw [liftWave_chart,liftWave_chart,hp]

end SeedCore.V5.B6Sphere

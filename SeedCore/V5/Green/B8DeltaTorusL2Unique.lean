import SeedCore.V5.Green.B8DeltaTorusL2

/-!
Existence and uniqueness for every square-integrable periodic source.
The solution is a continuous periodic function, so uniqueness includes
all points of all faces, rather than only equivalence classes.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Real Laplacian

namespace SeedCore.V5.B8Delta

variable {L : ℝ} {f g : R3 → ℝ}

theorem cubePeriodic_eq_of_ae (hL : 0 < L) (hp : cubePeriodic L f) (hq : cubePeriodic L g)
    (hf : Continuous f) (hg : Continuous g)
    (he : f =ᵐ[volume.restrict (periodCell L)] g) : f = g := by
  funext z
  have ht : (fun x ↦ f (x + z)) =ᵐ[volume.restrict (periodCell L)] (fun x ↦ g (x + z)) := by
    filter_upwards [(periodMove_preserving hL z).quasiMeasurePreserving.ae he] with x hx
    simpa only [periodMove, hp.wrap_eq, hq.wrap_eq] using hx
  have hu := ae_restrict_of_ae_restrict_of_subset
    (show periodInterior L ⊆ periodCell L from fun _ hy ↦ mem_periodCell_of_abs_lt hy) ht
  have h₀ : (0 : R3) ∈ periodInterior L := fun a ↦ by
    rw [PiLp.zero_apply, abs_zero]; exact half_pos hL
  simpa only [zero_add] using Measure.eqOn_open_of_ae_eq hu (isOpen_periodInterior L)
    (hf.comp (continuous_id.add continuous_const)).continuousOn
    (hg.comp (continuous_id.add continuous_const)).continuousOn h₀

theorem periodic_weak_zero (hL : 0 < L) (hi : IntegrableOn g (periodCell L) volume)
    (hm : (∫ y in periodCell L, g y) = 0)
    (he : ∀ ψ : R3 → ℝ, cubePeriodic L ψ → ContDiff ℝ 2 ψ →
      (∫ y in periodCell L, g y * (-(Δ ψ y))) = 0) :
    g =ᵐ[volume.restrict (periodCell L)] (0 : R3 → ℝ) := by
  refine ae_eq_of_periodic_pair hL hi ?_
  intro φ hp hφ
  have ht := he (torusPotential L φ) (torusPotential_periodic hL hp hφ.continuous)
    (torusPotential_contDiff hL (n := 2) (by decide) hφ)
  have he' (y : R3) : -(Δ (torusPotential L φ) y) = φ y - periodMean L φ :=
    congrFun (torusPotential_poisson hL hp hφ) y
  simp only [he', mul_sub] at ht
  rwa [integral_sub (integrable_period_mul hi hφ.continuous) (hi.mul_const _),
    integral_mul_const, hm, zero_mul, sub_zero] at ht

theorem torusInverseL2_unique (hL : 0 < L) (hf : MemLp f 2 (volume.restrict (periodCell L)))
    (hg : Continuous g) (hq : cubePeriodic L g) (hm : (∫ y in periodCell L, g y) = 0)
    (he : ∀ ψ : R3 → ℝ, cubePeriodic L ψ → ContDiff ℝ 2 ψ →
      (∫ y in periodCell L, g y * (-(Δ ψ y))) =
        ∫ y in periodCell L, periodNormalized L f y * ψ y) :
    g = ⇑(torusInverseL2 hL (hf.toLp f)) := by
  let u := torusInverseL2 hL (hf.toLp f)
  have h₁ := periodCell_integrable hL hg
  have h₂ := periodCell_integrable hL u.continuous
  refine cubePeriodic_eq_of_ae hL hq (torusInverseL2_periodic hL _) hg u.continuous ?_
  rw [← sub_ae_eq_zero]
  refine periodic_weak_zero hL (h₁.sub h₂) ?_ ?_
  · simp only [Pi.sub_apply]
    rw [integral_sub h₁ h₂, hm, torusInverseL2_integral_zero, sub_zero]
  · intro ψ hp hψ
    simp only [Pi.sub_apply, sub_mul]
    refine (integral_sub (integrable_period_mul h₁ (laplacian_continuous hψ).neg)
      (integrable_period_mul h₂ (laplacian_continuous hψ).neg)).trans ?_
    exact sub_eq_zero.mpr ((he ψ hp hψ).trans (torusInverseL2_weak hL hf hp hψ).symm)

theorem torus_poisson_L2_unique (hL : 0 < L) (hf : MemLp f 2 (volume.restrict (periodCell L))) :
    ∃! u : R3 → ℝ, Continuous u ∧ cubePeriodic L u ∧ (∫ y in periodCell L, u y) = 0 ∧
      ∀ ψ : R3 → ℝ, cubePeriodic L ψ → ContDiff ℝ 2 ψ →
        IntegrableOn (fun y ↦ u y * (-(Δ ψ y))) (periodCell L) volume ∧
        IntegrableOn (fun y ↦ periodNormalized L f y * ψ y) (periodCell L) volume ∧
        (∫ y in periodCell L, u y * (-(Δ ψ y))) =
          ∫ y in periodCell L, periodNormalized L f y * ψ y := by
  let u := torusInverseL2 hL (hf.toLp f)
  have : IsFiniteMeasure (volume.restrict (periodCell L)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hi : IntegrableOn (periodNormalized L f) (periodCell L) volume :=
    (hf.integrable (by norm_num)).sub (integrable_const _)
  refine ⟨u, ⟨u.continuous, torusInverseL2_periodic hL _, torusInverseL2_integral_zero hL _, ?_⟩, ?_⟩
  · intro ψ hp hψ
    exact ⟨integrable_period_mul (periodCell_integrable hL u.continuous) (laplacian_continuous hψ).neg,
      integrable_period_mul hi hψ.continuous, torusInverseL2_weak hL hf hp hψ⟩
  · rintro g ⟨hg, hq, hm, he⟩
    exact torusInverseL2_unique hL hf hg hq hm fun ψ hp hψ ↦ (he ψ hp hψ).2.2

end SeedCore.V5.B8Delta

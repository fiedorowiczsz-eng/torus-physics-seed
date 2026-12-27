import SeedCore.V5.Green.B8DeltaCells
import SeedCore.V5.Green.B8DeltaDecay

/-!
Physical fundamental cube of side L. A compact C² test supported strictly
inside the cube gives a classical Poisson pair with mean zero on both
sides and constant potential near every seam.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set WithLp InnerProductSpace Laplacian Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {L R : ℝ} {φ : R3 → ℝ}

def periodCell (L : ℝ) : Set R3 :=
  ofLp ⁻¹' Set.pi univ (fun _ ↦ Ico (-(L / 2)) (L / 2))

theorem volume_periodCell (L : ℝ) : volume (periodCell L) = ENNReal.ofReal L ^ 3 := by
  have hm : MeasurableSet (Set.pi univ (fun _ : Fin 3 ↦ Ico (-(L / 2)) (L / 2))) :=
    MeasurableSet.pi countable_univ fun _ _ ↦ measurableSet_Ico
  rw [periodCell, ← Measure.map_apply (PiLp.volume_preserving_ofLp _).measurable hm,
    (PiLp.volume_preserving_ofLp _).map_eq]
  simp [volume_pi_pi, Real.volume_Ico, show L / 2 - -(L / 2) = L by ring]

theorem periodCell_contains {x : R3} (hx : ‖x‖ < L / 2) : x ∈ periodCell L := by
  intro a _
  have he := (PiLp.norm_apply_le x a).trans_lt hx
  rw [Real.norm_eq_abs, abs_lt] at he
  exact ⟨he.1.le, he.2⟩

theorem integral_periodCell (hL : R < L / 2) (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) :
    (∫ x in periodCell L, φ x) = ∫ x, φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact hs x (hL.le.trans (le_of_not_gt (mt periodCell_contains hx)))

theorem integral_laplacian_zero (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x, -(Δ φ x)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : Δ φ = fun x ↦ ∑ i, along (b i) (along (b i) φ) x :=
    funext fun _ ↦ laplacian_eq_sum_along b hφ.contDiffAt
  have hi (i : Fin 3) : Integrable (along (b i) (along (b i) φ)) volume :=
    (along_continuous (along_contDiff hφ _) _).integrable_of_hasCompactSupport
      (along_compact (along_compact hc _) _)
  rw [he, integral_neg, integral_finsetSum _ (fun i _ ↦ hi i)]
  simp only [integral_along_zero (along_contDiff hφ _) (along_compact hc _),
    Finset.sum_const_zero, neg_zero]

/-- Solution normalized by its actual continuum mean. -/
def periodSolution (L : ℝ) (φ : R3 → ℝ) : R3 → ℝ :=
  φ - fun _ ↦ (∫ y, φ y) / L ^ 3

theorem periodSolution_poisson (hφ : ContDiff ℝ 2 φ) (L : ℝ) :
    ContDiff ℝ 2 (periodSolution L φ) ∧ Δ (periodSolution L φ) = Δ φ := by
  refine ⟨hφ.sub contDiff_const, ?_⟩
  funext x
  rw [periodSolution, hφ.contDiffAt.laplacian_sub contDiffAt_const]
  simp

theorem periodSolution_zero_mean (hL : R < L / 2) (hpos : 0 < L)
    (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ x in periodCell L, periodSolution L φ x) = 0 := by
  have hi : IntegrableOn φ (periodCell L) volume :=
    (hφ.integrable_of_hasCompactSupport hc).integrableOn
  have hfin : volume (periodCell L) ≠ ⊤ := by rw [volume_periodCell]; finiteness
  simp only [periodSolution, Pi.sub_apply]
  rw [integral_sub hi (integrableOn_const (C := (∫ y, φ y) / L ^ 3) hfin),
    integral_periodCell hL hs, setIntegral_const, measureReal_def, volume_periodCell,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hpos.le, smul_eq_mul,
    mul_div_cancel₀ _ (by positivity), sub_self]

theorem periodSource_zero_mean (hL : R < L / 2) (hs : ∀ x, R ≤ ‖x‖ → φ x = 0)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ x in periodCell L, -(Δ φ x)) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_laplacian_zero hφ hc]
  intro x hx
  have h : R < ‖x‖ := hL.trans_le (le_of_not_gt (mt periodCell_contains hx))
  have he : φ =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact hs y (le_of_lt hy)
  simp [(laplacian_congr_nhds he).eq_of_nhds]

theorem periodSolution_flat (hs : ∀ x, R ≤ ‖x‖ → φ x = 0) (L : ℝ)
    (x : R3) (hx : R < ‖x‖) :
    periodSolution L φ =ᶠ[𝓝 x] (fun _ ↦ -((∫ y, φ y) / L ^ 3)) := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  rw [periodSolution, Pi.sub_apply, hs y (le_of_lt hy), zero_sub]

end SeedCore.V5.B8Delta

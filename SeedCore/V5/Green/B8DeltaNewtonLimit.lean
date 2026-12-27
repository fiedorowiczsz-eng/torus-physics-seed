import SeedCore.V5.Green.B8DeltaShift
import SeedCore.V5.Green.B8DeltaTestLimit

/-!
Physical-space convergence of the rescaled inverse to the Newton potential
for every continuous compactly supported volume density. The sampling grid
and the observation point can move simultaneously.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ContinuousLinearMap Set Metric Filter
open scoped Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ} {f : R3 → ℝ}

theorem newton_continuous (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (newton f) :=
  hc.continuous_convolution_right (lsmul ℝ ℝ) green_locallyIntegrable hf

theorem newton_translate (f : R3 → ℝ) (x : R3) :
    newton f x = ∫ y, green y * f (y + x) := by
  rw [newton_eq, ← integral_add_right_eq_self (fun y ↦ green (y - x) • f y) x]
  simp only [add_sub_cancel_right, smul_eq_mul]

theorem meshNewton_near (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : Continuous f) (hc : HasCompactSupport f) (x : R3) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in l, ∀ i : Cube (k j), dist (grid (h j) i) x < δ →
      dist (meshNewton (k j) (h j) f i) (newton f x) < ε := by
  obtain ⟨R, hr, hs⟩ := compact_test_bound hc
  let B := ‖x‖ + 1
  let D := 6 * (2 * (R + B) + 3) ^ 2
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < D := by unfold D; positivity
  let η := ε / 2 / D
  have hη : 0 < η := by unfold η; positivity
  have hη' : D * η = ε / 2 := mul_div_cancel₀ _ hd.ne'
  obtain ⟨d, hd', hu⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) η hη
  have ht := sampledPotential_limit hh hL (f := fun y ↦ f (y + x)) (by fun_prop)
    (hc.comp_homeomorph (Homeomorph.addRight x))
  rw [← newton_translate] at ht
  refine ⟨min d 1, lt_min hd' one_pos, ?_⟩
  filter_upwards [hh.eventually self_mem_nhdsWithin,
    (hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos),
    (half_width_tendsto hh hL).eventually (eventually_ge_atTop (R + B)),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with j hj hj1 hkj hlim
  change 0 < h j at hj
  change R + B ≤ (↑(k j / 2) : ℝ) * h j at hkj
  intro i hi
  let z := grid (h j) i
  have hz : ‖z‖ ≤ B := by
    have hi' : dist z x < 1 := (lt_min_iff.mp hi).2
    rw [dist_eq_norm] at hi'
    unfold B
    linarith [norm_sub_norm_le z x]
  have hδ (y : R3) : |f (y + z) - f (y + x)| ≤ η := by
    rw [← Real.dist_eq]
    exact (hu (by rw [dist_add_left]; exact (lt_min_iff.mp hi).1)).le
  have hs' (y : R3) (hy : R + B ≤ ‖y‖) : f (y + z) - f (y + x) = 0 := by
    have h₁ := norm_sub_le (y + z) z
    have h₂ := norm_sub_le (y + x) x
    rw [add_sub_cancel_right] at h₁ h₂
    have hx : ‖x‖ ≤ B := le_add_of_nonneg_right zero_le_one
    rw [hs (y + z) (by linarith), hs (y + x) (by linarith), sub_zero]
  have he := sampledPotential_local_bound (k j) hj hj1 (by positivity : 0 ≤ R + B)
    (ψ := fun y ↦ f (y + z) - f (y + x)) hs' hη.le hδ
  rw [sampledPotential_sub, ← Real.dist_eq] at he
  rw [meshNewton_shift hj hs hkj i hz]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt (he.trans_eq hη') hlim).trans_eq
    (add_halves ε))

theorem meshNewton_tendsto (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : Continuous f) (hc : HasCompactSupport f) {x : R3} (i : ∀ j, Cube (k j))
    (hi : Tendsto (fun j ↦ grid (h j) (i j)) l (𝓝 x)) :
    Tendsto (fun j ↦ meshNewton (k j) (h j) f (i j)) l (𝓝 (newton f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hu⟩ := meshNewton_near hh hL hf hc x hε
  filter_upwards [hu, Metric.tendsto_nhds.mp hi δ hδ] with j hj hj'
  exact hj (i j) hj'

/-- Uniform in the observation node on every fixed physical compact set. -/
theorem meshNewton_uniform (hh : Tendsto h l (𝓝[>] 0))
    (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop)
    (hf : Continuous f) (hc : HasCompactSupport f) {S : Set R3} (hS : IsCompact S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ i : Cube (k j), grid (h j) i ∈ S →
      |meshNewton (k j) (h j) f i - newton f (grid (h j) i)| < ε := by
  have he (x : S) : ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in l, ∀ i : Cube (k j), grid (h j) i ∈ ball (x : R3) δ →
      |meshNewton (k j) (h j) f i - newton f (grid (h j) i)| < ε := by
    obtain ⟨d, hd, hu⟩ := meshNewton_near hh hL hf hc (x : R3) (half_pos hε)
    obtain ⟨η, hη, hv⟩ := Metric.continuousAt_iff.mp
      ((newton_continuous hf hc).continuousAt (x := (x : R3))) _ (half_pos hε)
    refine ⟨min d η, lt_min hd hη, ?_⟩
    filter_upwards [hu] with j hj
    intro i hi
    have hi' := lt_min_iff.mp (mem_ball.mp hi)
    have h₁ := hj i hi'.1
    have h₂ := hv hi'.2
    rw [dist_comm] at h₂
    rw [← Real.dist_eq]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  choose δ hδ hu using he
  let U := fun x : S ↦ ball (x : R3) (δ x)
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U (fun _ ↦ isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ _)⟩)
  have he' : ∀ᶠ j in l, ∀ x ∈ t, ∀ i : Cube (k j), grid (h j) i ∈ U x →
      |meshNewton (k j) (h j) f i - newton f (grid (h j) i)| < ε :=
    (eventually_all_finset t).mpr fun x _ ↦ hu x
  filter_upwards [he'] with j hj
  intro i hi
  obtain ⟨x, hx, hi'⟩ := mem_iUnion₂.mp (ht hi)
  exact hj x hx i hi'

end SeedCore.V5.B8Delta

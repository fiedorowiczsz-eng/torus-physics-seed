import SeedCore.V5.Green.B8DeltaDistribution
import SeedCore.V5.Green.B8DeltaGrid

/-!
A uniform order-zero estimate on each fixed physical support upgrades
convergence on individual tests to convergence in Mathlib's space of
distributions, with its topology of uniform convergence on compact sets.
-/

set_option autoImplicit false

noncomputable section

open Set Metric TopologicalSpace Filter
open scoped Distributions BoundedContinuousFunction Topology

namespace SeedCore.V5.B8Delta

variable {Ω : Opens R3} {n : ℕ∞} {ι : Type*} {l : Filter ι}
  {T : ι → 𝓓'^{n}(Ω, ℝ)} {S : 𝓓'^{n}(Ω, ℝ)}

/-- One bound for the whole family on each fixed support, independent of
the test, up to its supremum norm. -/
def boundedOnTestSupports (T : ι → 𝓓'^{n}(Ω, ℝ)) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ φ : 𝓓^{n}(Ω, ℝ),
    (∀ x, R ≤ ‖x‖ → φ x = 0) → ∀ B : ℝ, 0 ≤ B → (∀ x, ‖φ x‖ ≤ B) → ‖T j φ‖ ≤ C * B

theorem boundedOnTestSupports.toCLM [TopologicalSpace ι] [DiscreteTopology ι]
    (h : boundedOnTestSupports T) :
    ∃ A : 𝓓^{n}(Ω, ℝ) →L[ℝ] (ι →ᵇ ℝ), ∀ φ j, A φ j = T j φ := by
  have hb (φ : 𝓓^{n}(Ω, ℝ)) : ∃ B, ∀ j, ‖T j φ‖ ≤ B := by
    obtain ⟨R, hr, hs⟩ := compact_test_bound φ.hasCompactSupport
    obtain ⟨C, _, hc⟩ := h R hr
    obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    exact ⟨C * B, fun j ↦ hc j φ hs B ((norm_nonneg _).trans (hB 0)) hB⟩
  let A : 𝓓^{n}(Ω, ℝ) → ι →ᵇ ℝ := fun φ ↦
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun j ↦ T j φ)
      (hb φ).choose (hb φ).choose_spec
  have ha (φ ψ : 𝓓^{n}(Ω, ℝ)) : A (φ + ψ) = A φ + A ψ :=
    BoundedContinuousFunction.ext fun j ↦ map_add (T j) φ ψ
  have hs (c : ℝ) (φ : 𝓓^{n}(Ω, ℝ)) : A (c • φ) = c • A φ :=
    BoundedContinuousFunction.ext fun j ↦ map_smul (T j) c φ
  refine ⟨TestFunction.mkCLM ℝ A ha hs ?_, fun _ _ ↦ rfl⟩
  intro K hK
  obtain ⟨R, hr, hR⟩ := K.isCompact.isBounded.exists_pos_norm_lt
  obtain ⟨C, hC, hc⟩ := h R hr
  let B : 𝓓^{n}_{K}(R3, ℝ) → ι →ᵇ ℝ := A ∘ TestFunction.ofSupportedIn hK
  have hnorm (φ : 𝓓^{n}_{K}(R3, ℝ)) : ‖B φ‖ ≤ C * ‖(φ : R3 →ᵇ ℝ)‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun j ↦ ?_
    apply hc j (TestFunction.ofSupportedIn hK φ) _ _ (norm_nonneg _)
    · exact fun x ↦ BoundedContinuousFunction.norm_coe_le_norm (φ : R3 →ᵇ ℝ) x
    · intro x hx
      exact image_eq_zero_of_notMem_tsupport (f := (φ : R3 → ℝ))
        (fun hmem ↦ (hR x (φ.tsupport_subset hmem)).not_ge hx)
  let L : 𝓓^{n}_{K}(R3, ℝ) →L[ℝ] ι →ᵇ ℝ :=
    ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ B
      (fun φ ψ ↦ ha (TestFunction.ofSupportedIn hK φ) (TestFunction.ofSupportedIn hK ψ))
      (fun c φ ↦ hs c (TestFunction.ofSupportedIn hK φ))
      ⟨{0}, C, hC, fun φ ↦ by
        simpa [ContDiffMapSupportedIn.norm_toBoundedContinuousFunction ℝ φ] using hnorm φ⟩
  exact L.continuous

theorem boundedOnTestSupports.uniform (hb : boundedOnTestSupports T)
    (ht : ∀ φ, Tendsto (fun j ↦ T j φ) l (𝓝 (S φ))) {K : Set (𝓓^{n}(Ω, ℝ))}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ φ ∈ K, dist (T j φ) (S φ) < ε := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨A, hA⟩ := hb.toCLM
  let U := fun φ : K ↦ (A ⁻¹' ball (A φ) (ε / 3)) ∩ (S ⁻¹' ball (S φ) (ε / 3))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U
    (fun _ ↦ (isOpen_ball.preimage A.continuous).inter (isOpen_ball.preimage S.continuous))
    (fun φ hφ ↦ mem_iUnion.mpr ⟨⟨φ, hφ⟩, (show A φ ∈ ball (A φ) (ε / 3) from
      mem_ball_self (by positivity)), (show S φ ∈ ball (S φ) (ε / 3) from
      mem_ball_self (by positivity))⟩)
  have he : ∀ᶠ j in l, ∀ φ ∈ s, dist (T j φ) (S φ) < ε / 3 :=
    (eventually_all_finset s).mpr fun φ _ ↦ Metric.tendsto_nhds.mp (ht φ) _ (by positivity)
  filter_upwards [he] with j hj
  intro φ hφ
  obtain ⟨ψ, hψ, hu⟩ := mem_iUnion₂.mp (hs hφ)
  have h₁ : dist (T j φ) (T j ψ) < ε / 3 := by
    rw [← hA, ← hA]
    exact (BoundedContinuousFunction.dist_coe_le_dist j).trans_lt (mem_ball.mp hu.1)
  have h₂ : dist (S φ) (S ψ) < ε / 3 := mem_ball.mp hu.2
  rw [dist_comm] at h₂
  linarith [hj ψ hψ, dist_triangle (T j φ) (T j ψ) (S ψ),
    dist_triangle (T j φ) (S ψ) (S φ)]

theorem boundedOnTestSupports.tendsto (hb : boundedOnTestSupports T)
    (ht : ∀ φ, Tendsto (fun j ↦ T j φ) l (𝓝 (S φ))) :
    Tendsto T l (𝓝 S) := by
  have hB := CompactConvergenceCLM.hasBasis_nhds_zero_of_basis
    (E := 𝓓^{n}(Ω, ℝ)) (F := ℝ) (σ := RingHom.id ℝ) Metric.nhds_basis_ball
  rw [← tendsto_sub_nhds_zero_iff, hB.tendsto_right_iff]
  rintro ⟨K, ε⟩ ⟨hK, hε⟩
  filter_upwards [hb.uniform ht hK hε] with j hj
  intro φ hφ
  change T j φ - S φ ∈ ball (0 : ℝ) ε
  rw [mem_ball, dist_zero_right, ← dist_eq_norm]
  exact hj φ hφ

end SeedCore.V5.B8Delta

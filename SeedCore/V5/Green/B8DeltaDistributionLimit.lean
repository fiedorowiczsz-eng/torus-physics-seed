import SeedCore.V5.Green.B8DeltaCompactConvergence
import SeedCore.V5.Green.B8DeltaTestLimit
import SeedCore.V5.Green.B8DeltaIntegrability

/-!
Atomic Green measures and regularized potentials converge in the topology
of distributions. For finite order, take two continuous derivatives from
order zero to order two. On smooth tests use the basis-independent trace.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter TopologicalSpace InnerProductSpace Metric
open scoped Distributions Topology

namespace SeedCore.V5.B8Delta

variable {α : Type*} {l : Filter α} {k : α → ℕ} {h : α → ℝ}
  {Ω : Opens R3} {n : ℕ∞}

theorem tendsto_distribution_of_bound {T : α → 𝓓'^{n}(Ω, ℝ)} {S : 𝓓'^{n}(Ω, ℝ)}
    {p : α → Prop} (hp : ∀ᶠ j in l, p j)
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ j, p j → ∀ φ : 𝓓^{n}(Ω, ℝ),
      (∀ x, R ≤ ‖x‖ → φ x = 0) → ∀ B : ℝ, 0 ≤ B → (∀ x, ‖φ x‖ ≤ B) → ‖T j φ‖ ≤ C * B)
    (ht : ∀ φ, Tendsto (fun j ↦ T j φ) l (𝓝 (S φ))) :
    Tendsto T l (𝓝 S) := by
  classical
  let T' : α → 𝓓'^{n}(Ω, ℝ) := fun j ↦ if p j then T j else 0
  have he : T' =ᶠ[l] T := hp.mono fun j hj ↦ by simp [T', hj]
  have hb' : boundedOnTestSupports T' := by
    intro R hr
    obtain ⟨C, hC, hc⟩ := hb R hr
    refine ⟨C, hC, ?_⟩
    intro j φ hs B hB hφ
    by_cases hj : p j
    · simpa only [T', hj, ↓reduceIte] using hc j hj φ hs B hB hφ
    · simp only [T', hj, ↓reduceIte]
      change ‖(0 : ℝ)‖ ≤ C * B
      rw [norm_zero]
      exact mul_nonneg hC hB
  refine (hb'.tendsto (S := S) (fun φ ↦ (ht φ).congr' ?_)).congr' he
  filter_upwards [he] with j hj
  rw [hj]

/-- Atoms at the actual grid locations with weights h³ times the SEED potential. -/
def gridDistribution (Ω : Opens R3) (n : ℕ∞) (k : ℕ) (h : ℝ) : 𝓓'^{n}(Ω, ℝ) :=
  ∑ i : Cube k, (h ^ 3 * (pointGreen k i / h)) • Distribution.delta (grid h i)

theorem gridDistribution_apply (k : ℕ) (h : ℝ) (φ : 𝓓^{n}(Ω, ℝ)) :
    gridDistribution Ω n k h φ = sampledPotential k h φ := by
  let ev : 𝓓'^{n}(Ω, ℝ) →+ ℝ :=
    { toFun := fun T ↦ T φ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change ev (gridDistribution Ω n k h) = _
  rw [gridDistribution, map_sum]
  rfl

theorem distribution_ofFun_real {g : R3 → ℝ} (hg : LocallyIntegrable g volume)
    (φ : 𝓓^{n}(Ω, ℝ)) :
    Distribution.ofFun Ω g volume n φ = ∫ x, g x * φ x := by
  rw [Distribution.ofFun_apply (hg.locallyIntegrableOn Ω)]
  simp only [smul_eq_mul, mul_comm]

theorem tendsto_gridDistribution (Ω : Opens R3) (n : ℕ∞)
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ gridDistribution Ω n (k j) (h j)) l
      (𝓝 (Distribution.ofFun Ω green volume n)) := by
  have hp : ∀ᶠ j in l, 0 < h j ∧ h j ≤ 1 :=
    (hh.eventually self_mem_nhdsWithin).and
      ((hh.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos))
  refine tendsto_distribution_of_bound hp ?_ ?_
  · intro R hr
    refine ⟨6 * (2 * R + 3) ^ 2, by positivity, ?_⟩
    intro j hj φ hs B hB hφ
    rw [gridDistribution_apply, Real.norm_eq_abs]
    exact sampledPotential_local_bound (k j) hj.1 hj.2 hr.le hs hB
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hφ x)
  · intro φ
    simp only [distribution_ofFun_real green_locallyIntegrable, gridDistribution_apply]
    exact sampledPotential_limit hh hL φ.continuous φ.hasCompactSupport

/-- Pairing the atomic measures with the classical derivatives of order-two
tests gives convergence to the Dirac delta, uniformly on compact sets of tests. -/
theorem tendsto_gridDistribution_trace (Ω : Opens R3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ -(∑ i, Distribution.lineDerivCLM (k := 1) (n := 2) (b i)
      (Distribution.lineDerivCLM (k := 0) (n := 1) (b i)
        (gridDistribution Ω 0 (k j) (h j))))) l (𝓝 (Distribution.delta (0 : R3))) := by
  rw [← coulomb_distribution_C2 Ω b]
  apply Filter.Tendsto.neg
  apply tendsto_finsetSum
  intro i _
  exact ((Distribution.lineDerivCLM (Ω := Ω) (F := ℝ) (k := 1) (n := 2) (b i)).continuous.tendsto
    _).comp (((Distribution.lineDerivCLM (Ω := Ω) (F := ℝ) (k := 0) (n := 1) (b i)).continuous.tendsto
      _).comp (tendsto_gridDistribution Ω 0 hh hL))

theorem tendsto_neg_laplacian_gridDistribution (Ω : Opens R3)
    (hh : Tendsto h l (𝓝[>] 0)) (hL : Tendsto (fun j ↦ (k j : ℝ) * h j) l atTop) :
    Tendsto (fun j ↦ -(LineDeriv.laplacianCLM ℝ R3 𝓓'(Ω, ℝ)
      (gridDistribution Ω ⊤ (k j) (h j)))) l (𝓝 (Distribution.delta (0 : R3))) := by
  rw [← coulomb_distribution Ω]
  exact (((LineDeriv.laplacianCLM ℝ R3 𝓓'(Ω, ℝ)).continuous.tendsto _).comp
    (tendsto_gridDistribution Ω ⊤ hh hL)).neg

theorem tendsto_source_distribution (Ω : Opens R3) (n : ℕ∞) :
    Tendsto (fun ε ↦ Distribution.ofFun Ω (source ε) volume n) (𝓝[>] 0)
      (𝓝 (Distribution.delta (0 : R3))) := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine tendsto_distribution_of_bound hp ?_ ?_
  · intro R _
    refine ⟨1, zero_le_one, ?_⟩
    intro ε hε φ _ B _ hφ
    rw [distribution_ofFun_real (integrable_source hε).locallyIntegrable,
      ← integral_source hε, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((integrable_source hε).mul_const B) ?_
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (source_nonneg ε x)]
    exact mul_le_mul_of_nonneg_left (hφ x) (source_nonneg ε x)
  · intro φ
    rw [Distribution.delta_apply]
    refine (tendsto_integral_source_smul φ.continuous φ.hasCompactSupport).congr' ?_
    filter_upwards [hp] with ε hε
    exact (distribution_ofFun_real (integrable_source hε).locallyIntegrable φ).symm

theorem tendsto_greenReg_distribution (Ω : Opens R3) (n : ℕ∞) :
    Tendsto (fun ε ↦ Distribution.ofFun Ω (greenReg ε) volume n) (𝓝[>] 0)
      (𝓝 (Distribution.ofFun Ω green volume n)) := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine tendsto_distribution_of_bound hp ?_ ?_
  · intro R hr
    refine ⟨R ^ 2 / 2, by positivity, ?_⟩
    intro ε hε φ hs B _ hφ
    rw [distribution_ofFun_real (greenReg_contDiff hε).continuous.locallyIntegrable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : R3) R)
        (fun x hx ↦ by rw [hs x (not_lt.mp (mt mem_ball_zero_iff.mpr hx)), mul_zero]),
      ← integral_green_ball hr, ← integral_mul_const]
    have hi := (green_locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : R3) R)).mono_set ball_subset_closedBall
    refine norm_integral_le_of_norm_le (hi.mul_const B) ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : R3))] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (greenReg_nonneg ε x)]
    exact mul_le_mul (greenReg_le_green ε hx) (hφ x) (norm_nonneg _) (green_nonneg x)
  · intro φ
    rw [distribution_ofFun_real green_locallyIntegrable]
    refine ((tendsto_integral_greenReg_smul φ.continuous φ.hasCompactSupport).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hp] with ε hε
    exact (distribution_ofFun_real (greenReg_contDiff hε).continuous.locallyIntegrable φ).symm

end SeedCore.V5.B8Delta

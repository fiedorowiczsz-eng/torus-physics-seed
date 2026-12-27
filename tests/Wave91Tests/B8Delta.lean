import SeedCore.V5.Green.B8DeltaBias
import SeedCore.V5.Green.B8DeltaCenteredDistance
import SeedCore.V5.Green.B8DeltaDipoleCorrection
import SeedCore.V5.Green.B8DeltaElectricAtoms
import SeedCore.V5.Green.B8DeltaElectricBias
import SeedCore.V5.Green.B8DeltaElectricRate
import SeedCore.V5.Green.B8DeltaJointEstimate
import SeedCore.V5.Green.B8DeltaMomentSharp
import SeedCore.V5.Green.B8DeltaMomentWeight
import SeedCore.V5.Green.B8DeltaNormalizedOperator
import SeedCore.V5.Green.B8DeltaRate
import SeedCore.V5.Green.B8DeltaRenormalizedLimit
import SeedCore.V5.Green.B8DeltaSampling
import SeedCore.V5.Green.B8DeltaTorusComplex
import SeedCore.V5.Green.B8DeltaTwoCube
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Concrete checks of normalization, sign, test support and the zero mode. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Laplacian Filter Real
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeHodge SeedCore.L5_CoulombAndGreen
open scoped Topology Distributions

namespace SeedCore.V5.B8Delta.Tests

def bump (a : R3) : ContDiffBump a := ⟨1, 2, by norm_num, by norm_num⟩

theorem bump_center (a : R3) : bump a a = 1 :=
  (bump a).eventuallyEq_one.eq_of_nhds

abbrev testAxes := EuclideanSpace.basisFun (Fin 3) ℝ

theorem unit_distance_value (i : Fin 3) : green (testAxes i) = 1 / (4 * π) := by
  rw [green, testAxes.orthonormal.norm_eq_one, mul_one]

theorem regularized_value_at_origin : Δ (greenReg 2) 0 = -(3 / (32 * π)) := by
  have he := neg_laplacian_greenReg_at (x := 0) (ε := 2) (by norm_num)
  have hs : source 2 0 = 3 / (32 * π) := by
    unfold source sourceProfile
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  linarith

theorem sign_on_unit_bump :
    (∫ x, green x * Δ (bump 0 : R3 → ℝ) x) = -1 := by
  have he : (∫ x, green x * (-(Δ (bump 0 : R3 → ℝ) x))) = bump 0 0 :=
    (coulomb_fundamental_solution (bump 0).contDiff (bump 0).hasCompactSupport).2
  simp only [mul_neg, integral_neg, bump_center] at he
  exact neg_eq_iff_eq_neg.mp he

theorem off_support_evaluation (a : R3) (ha : 2 ≤ ‖a‖) :
    (∫ x, green (x - a) • (-(Δ (bump 0 : R3 → ℝ) x))) = 0 := by
  rw [integral_green_shift_neg_laplacian a (bump 0).contDiff (bump 0).hasCompactSupport]
  apply (bump 0).zero_of_le_dist
  rw [dist_zero_right]
  exact ha

theorem complex_evaluation :
    let ψ : R3 → ℂ := fun x ↦ bump 0 x • Complex.I
    (∫ x, (green x : ℂ) * (-(Δ ψ x))) = Complex.I := by
  intro ψ
  have hψ : ContDiff ℝ 2 ψ := (bump 0).contDiff.smul contDiff_const
  have hc : HasCompactSupport ψ := (bump 0).hasCompactSupport.smul_right
    (f' := fun _ ↦ Complex.I)
  rw [(coulomb_fundamental_solution_complex hψ hc).2]
  simp [ψ, bump_center]

theorem single_site_removes_entire_source {h : ℝ} (hh : 0 < h) :
    latticePair (n := side 0) h (neutralPoint 0) (fun _ ↦ 7) = 0 := by
  rw [latticePair_neutralPoint hh]
  have hc : Fintype.card (Tor 0) = 1 := by simp [Tor, side,
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.Sites]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
  norm_num

theorem neutral_dipole_vanishes {m : ℕ} {h : ℝ} (hh : 0 < h) (p : Tor m)
    (u : Tor m → ℝ) : latticePair h (dipole p p) u = 0 := by
  rw [latticePair_dipole hh, sub_self]

theorem separated_unit_pair {h : ℝ} (hh : 0 < h) :
    latticePair (n := side 1) h (dipole 0 (fun _ ↦ 1)) (siteCharge 0) = 1 := by
  have hn : (fun _ ↦ 1 : Tor 1) ≠ 0 := by
    intro he
    have hu : (1 : Fin 2) = 0 := congrFun he 0
    exact one_ne_zero hu
  rw [latticePair_dipole hh, siteCharge_eq, siteCharge_eq, ite_eq_left rfl, ite_eq_right hn, sub_zero]

theorem newton_unit_bump :
    Δ (newton (bump 0 : R3 → ℝ)) 0 = -1 := by
  have he := congrFun (poisson_newton (bump 0).contDiff (bump 0).hasCompactSupport).2 0
  rw [Pi.neg_apply, bump_center] at he
  exact neg_eq_iff_eq_neg.mp he

theorem single_site_grid {h : ℝ} (hh : 0 < h) :
    gridPair 0 h (bump 0) = 0 := by
  rw [gridPair_eq 0 hh, gridMean]
  have he : ∀ i : Cube 0, i = center 0 := fun i ↦
    funext fun a ↦ Subsingleton.elim (α := Fin 1) (i a) (center 0 a)
  have hx : ∀ i : Cube 0, bump 0 (grid h i) = 1 := by
    intro i
    rw [he i, grid_center, bump_center]
  simp only [hx, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cube_card, bump_center]
  norm_num

theorem diagonal_unit_response :
    Tendsto (fun n : ℕ ↦ sampledPotential ((n + 1) ^ 2) (1 / ((n : ℝ) + 1))
      (fun x ↦ -(Δ (bump 0 : R3 → ℝ) x))) atTop (𝓝 1) := by
  have h := sampledPotential_coulomb_diagonal (bump 0).contDiff (bump 0).hasCompactSupport
  rw [show (∫ x, green x * (-(Δ (bump 0 : R3 → ℝ) x))) = bump 0 0 from
    integral_green_neg_laplacian (bump 0).contDiff (bump 0).hasCompactSupport, bump_center] at h
  exact h

theorem diagonal_complex_response :
    let ψ : R3 → ℂ := fun x ↦ bump 0 x • Complex.I
    Tendsto (fun n : ℕ ↦ sampledPotentialComplex ((n + 1) ^ 2) (1 / ((n : ℝ) + 1))
      (fun x ↦ -(Δ ψ x))) atTop (𝓝 Complex.I) := by
  intro ψ
  have hψ : ContDiff ℝ 2 ψ := (bump 0).contDiff.smul contDiff_const
  have hc : HasCompactSupport ψ := (bump 0).hasCompactSupport.smul_right
    (f' := fun _ ↦ Complex.I)
  have he := sampledPotentialComplex_poisson (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 hψ hc
  rw [show ψ 0 = Complex.I by simp [ψ, bump_center]] at he
  exact he

def axisNode (n : ℕ) : Cube ((n + 1) ^ 2) :=
  Function.update (center ((n + 1) ^ 2)) 0
    ⟨(n + 1) ^ 2 / 2 + (n + 1), by
      by_cases hn : n = 0
      · subst n
        decide
      have he : 2 * (n + 1) ≤ (n + 1) ^ 2 := by nlinarith [Nat.pos_of_ne_zero hn]
      omega⟩

theorem axisNode_location (n : ℕ) :
    grid (1 / ((n : ℝ) + 1)) (axisNode n) = testAxes 0 := by
  ext a
  by_cases ha : a = 0
  · subst a
    simp [grid_apply, axisNode, testAxes]
    field_simp
  · simp [grid_apply, axisNode, ha, center, testAxes]

theorem unit_axis_limit :
    Tendsto (fun n : ℕ ↦ scaledGreen (1 / ((n : ℝ) + 1)) (axisNode n)) atTop
      (𝓝 (1 / (4 * π))) := by
  have hx : testAxes 0 ≠ 0 := by
    intro h
    have hu := testAxes.orthonormal.norm_eq_one 0
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have he := scaledGreen_tendsto (K := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 axisNode hx
    (by simp only [axisNode_location]; exact tendsto_const_nhds)
  rw [testAxes.orthonormal.norm_eq_one, mul_one] at he
  exact he

theorem unit_axis_interaction :
    Tendsto (fun n : ℕ ↦
      dipoleEnergy (m := (n + 1) ^ 2) (1 / ((n : ℝ) + 1)) 1
        (center ((n + 1) ^ 2)) (axisNode n) -
      selfEnergy (m := (n + 1) ^ 2) (1 / ((n : ℝ) + 1)) 1 (center ((n + 1) ^ 2)) -
      selfEnergy (m := (n + 1) ^ 2) (1 / ((n : ℝ) + 1)) 1 (axisNode n))
      atTop (𝓝 (-(1 / (4 * π)))) := by
  simp only [dipole_interaction, one_pow, neg_one_mul]
  exact unit_axis_limit.neg

theorem L2_on_ball_containing_pole :
    Tendsto (fun n : ℕ ↦ ∫ x in Metric.closedBall (0 : R3) 1,
      ‖cellPotential ((n + 1) ^ 2) (1 / ((n : ℝ) + 1)) x - green x‖ ^ 2)
      atTop (𝓝 0) :=
  (cellPotential_L2 (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 (isCompact_closedBall _ _)).2

theorem exact_source_moment :
    (∫ x, source (1 / 2) x * ‖x‖) = 1 := by
  rw [integral_source_norm (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

theorem unit_ball_mass :
    (∫ x in Metric.ball (0 : R3) 1, green x) = 1 / 2 := by
  rw [integral_green_ball one_pos, one_pow]

theorem critical_power_on_unit_ball :
    ¬ IntegrableOn (fun x ↦ green x ^ (3 : ℝ)) (Metric.ball (0 : R3) 1) volume := by
  rw [green_power_integrableOn_ball_iff one_pos]
  exact lt_irrefl _

theorem even_period_wrap :
    let i : Cube 3 := fun _ ↦ Fin.last 3
    grid 1 i 0 = 2 ∧ grid 1 (after (n := side 3) 0 i) 0 = -1 := by
  intro i
  norm_num [i, grid_apply, after]

theorem nonneutral_source_failure {m : ℕ} (p : Tor m) :
    lap (lapGreen (siteCharge p)) ≠ siteCharge p := by
  intro he
  have ha := congrArg (fun u : Tor m → ℝ ↦ ∑ i, u i) he
  rw [lap_sum_zero, sum_siteCharge] at ha
  exact zero_ne_one ha

theorem exact_two_cube_pair :
    dipoleEnergy (m := 1) 1 1 0 (after 0 0) = 7 / 48 := by
  have h := dipole_interaction (m := 1) 1 1 0 (after 0 0)
  have he := chargeGreen_translation (m := 1) 0 0 (after 0 0)
  rw [add_zero] at he
  rw [selfEnergy, selfEnergy, he, twoCube_diagonal, twoCube_adjacent] at h
  linarith

theorem exact_two_cube_interaction :
    dipoleEnergy (m := 1) 1 1 0 (after 0 0) -
      selfEnergy (m := 1) 1 1 0 - selfEnergy (m := 1) 1 1 (after 0 0) = -(1 / 192) := by
  rw [dipole_interaction, twoCube_adjacent]
  norm_num

theorem local_L2_norm_diagonal :
    let S := Metric.closedBall (0 : R3) 1
    Tendsto (fun n : ℕ ↦ ((memLp_cellPotential ((n + 1) ^ 2)
      (1 / ((n : ℝ) + 1)) 2).restrict S).toLp _) atTop
      (𝓝 ((memLp_green_compact (isCompact_closedBall (0 : R3) 1)
        (p := 2) two_ne_zero ENNReal.ofNat_ne_top (by norm_num)).toLp green)) := by
  intro S
  exact cellPotential_tendsto_L2 (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 (isCompact_closedBall _ _)

/-- Compact test that is genuinely only C² at the pole. -/
def finiteTest (x : R3) := bump 0 x * (1 + (x 0) ^ (5 / 2 : ℝ))

theorem finiteTest_C2 : ContDiff ℝ 2 finiteTest := by
  have hc : ContDiff ℝ (2 : ℕ) (fun x : R3 ↦ x 0) := by fun_prop
  have hr := hc.rpow_const_of_le (p := (5 / 2 : ℝ)) (by norm_num)
  exact (bump 0).contDiff.mul (contDiff_const.add hr)

theorem finiteTest_compact : HasCompactSupport finiteTest := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2)
  intro x hx
  rw [Metric.mem_closedBall]
  by_contra! h
  have he : bump 0 x = 0 := (bump 0).zero_of_le_dist h.le
  exact hx (by rw [finiteTest, he, zero_mul])

theorem finiteTest_value : finiteTest 0 = 1 := by
  simp [finiteTest, bump_center, Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]

theorem fractional_power_not_C3 :
    ¬ ContDiffAt ℝ 3 (fun t : ℝ ↦ t ^ (5 / 2 : ℝ)) 0 := by
  intro h
  have hd := (h.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
  rw [Real.deriv_rpow_const', deriv_const_mul_field', Real.deriv_rpow_const',
    show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hd
  have he : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 := by
    have hu : ContDiffAt ℝ 1 (fun t : ℝ ↦ (4 / 15 : ℝ) *
        (5 / 2 * (3 / 2 * t ^ (1 / 2 : ℝ)))) 0 := contDiffAt_const.mul hd
    exact hu.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
  exact Real.not_differentiableAt_rpow_const_zero (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num) he.differentiableAt_one

theorem finiteTest_not_C3 : ¬ ContDiffAt ℝ 3 finiteTest 0 := by
  intro h
  have hs : ContDiffAt ℝ 3 (fun t : ℝ ↦ t • testAxes 0) 0 := by fun_prop
  have hp : ContDiffAt ℝ 3 finiteTest ((0 : ℝ) • testAxes 0) := by simpa using h
  have hc : ContDiffAt ℝ 3 (fun t : ℝ ↦ finiteTest (t • testAxes 0) - 1) 0 :=
    (hp.comp 0 hs).sub contDiffAt_const
  apply fractional_power_not_C3
  apply hc.congr_of_eventuallyEq
  have he : Tendsto (fun t : ℝ ↦ t • testAxes 0) (𝓝 0) (𝓝 0) := by
    simpa using hs.continuousAt.tendsto
  filter_upwards [he.eventually (bump 0).eventuallyEq_one] with t ht
  change bump 0 (t • testAxes 0) = 1 at ht
  rw [finiteTest, ht]
  simp [testAxes]

theorem finiteTest_response :
    Integrable (fun x ↦ green x * (-(Δ finiteTest x))) volume ∧
      (∫ x, green x * (-(Δ finiteTest x))) = 1 :=
  ⟨integrable_green_neg_laplacian finiteTest_C2 finiteTest_compact,
   (integral_green_neg_laplacian finiteTest_C2 finiteTest_compact).trans finiteTest_value⟩

theorem finiteTest_discrete_response :
    Tendsto (fun n : ℕ ↦ sampledPotential ((n + 1) ^ 2) (1 / ((n : ℝ) + 1))
      (fun x ↦ -(Δ finiteTest x))) atTop (𝓝 1) := by
  have he := sampledPotential_poisson (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 finiteTest_C2 finiteTest_compact
  rwa [finiteTest_value] at he

theorem fixed_bump_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ i : Cube k,
      |meshNewton k (periodMesh 6 k) (fun x ↦ -(Δ (bump 0 : R3 → ℝ) x)) i -
        periodSolution 6 (bump 0) (grid (periodMesh 6 k) i)| ≤ C * periodMesh 6 k ^ 2 := by
  apply meshNewton_fixed_rate (by norm_num : (0 : ℝ) < 2) (by norm_num) _
    (bump 0).contDiff (bump 0).hasCompactSupport
  intro x hx
  exact (bump 0).zero_of_le_dist (by rwa [dist_zero_right])

theorem mesh_on_unit_ball {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Cube ((n + 1) ^ 2),
      grid (1 / ((n : ℝ) + 1)) i ∈ Metric.closedBall (0 : R3) 1 →
      |meshNewton ((n + 1) ^ 2) (1 / ((n : ℝ) + 1)) (bump 0) i -
        newton (bump 0 : R3 → ℝ) (grid (1 / ((n : ℝ) + 1)) i)| < ε :=
  meshNewton_uniform (k := fun n : ℕ ↦ (n + 1) ^ 2) expanding_cube_parameters.1
    expanding_cube_parameters.2 (bump 0).continuous (bump 0).hasCompactSupport
    (isCompact_closedBall _ _) hε

def axisCoordinate : R3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0

def testMode (x : R3) := Real.cos (axisCoordinate x)

theorem testMode_periodic : cubePeriodic (2 * π) testMode := by
  intro a x
  change Real.cos ((x + (2 * π) • axes a) 0) = Real.cos (x 0)
  fin_cases a <;> simp [axes, Real.cos_add_two_pi]

theorem testMode_smooth : ContDiff ℝ 4 testMode := by
  unfold testMode
  fun_prop

theorem testMode_laplacian : -(Δ testMode) = testMode := by
  have he (v : R3) : along v testMode = fun x ↦ -Real.sin (axisCoordinate x) * v 0 := by
    funext x
    unfold along testMode
    rw [(axisCoordinate.hasFDerivAt.cos).fderiv]
    rfl
  have h₀ : along (axes 0) testMode = fun x ↦ -Real.sin (axisCoordinate x) := by
    rw [he]
    simp [axes]
  have h₁ : along (axes 1) testMode = fun _ ↦ 0 := by
    rw [he]
    simp [axes]
  have h₂ : along (axes 2) testMode = fun _ ↦ 0 := by
    rw [he]
    simp [axes]
  have h₀' (x : R3) : along (axes 0) (fun y ↦ -Real.sin (axisCoordinate y)) x = -testMode x := by
    change fderiv ℝ (-(fun y : R3 ↦ Real.sin (axisCoordinate y))) x (axes 0) = -testMode x
    rw [(axisCoordinate.hasFDerivAt.sin.neg).fderiv]
    change -(Real.cos (axisCoordinate x) * axes 0 0) = -testMode x
    simp [axes, testMode]
  have hd : ContDiff ℝ 2 testMode := testMode_smooth.of_le (by norm_num)
  funext x
  rw [Pi.neg_apply, laplacian_eq_sum_along axes hd.contDiffAt, Fin.sum_univ_three,
    h₀, h₁, h₂, h₀']
  simp [along]

theorem exact_periodic_mode_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ i : Cube k,
      |meshNewton k (periodMesh (2 * π) k) testMode i -
        testMode (grid (periodMesh (2 * π) k) i)| ≤ C * periodMesh (2 * π) k ^ 2 := by
  have hm := periodMean_neg_laplacian (by positivity) testMode_periodic testMode_smooth
  rw [testMode_laplacian] at hm
  have he := meshNewton_periodic_rate (by positivity) testMode_periodic testMode_smooth
  simpa only [testMode_laplacian, periodNormalized, Pi.sub_apply, hm, sub_zero] using he

theorem full_distribution_limit :
    Tendsto (fun n : ℕ ↦ -(LineDeriv.laplacianCLM ℝ R3 𝓓'(⊤, ℝ)
      (gridDistribution ⊤ ⊤ ((n + 1) ^ 2) (1 / ((n : ℝ) + 1))))) atTop
      (𝓝 (Distribution.delta (0 : R3))) :=
  tendsto_neg_laplacian_gridDistribution (k := fun n : ℕ ↦ (n + 1) ^ 2)
    ⊤ expanding_cube_parameters.1 expanding_cube_parameters.2

theorem sharp_bias_sign :
    let ψ : R3 → ℝ := (bump 0 : R3 → ℝ) * testMode
    Tendsto (fun ε ↦ (biasScale ε)⁻¹ *
      ((∫ x, greenReg ε x * (-(Δ ψ x))) - 1)) (𝓝[>] 0) (𝓝 (-(1 / 2))) := by
  intro ψ
  have hf : ContDiff ℝ 2 ψ := (bump 0).contDiff.mul (testMode_smooth.of_le (by norm_num))
  have hc : HasCompactSupport ψ := (bump 0).hasCompactSupport.mul_right
  have he : ψ =ᶠ[𝓝 0] testMode := by
    filter_upwards [(bump 0).eventuallyEq_one] with y hy
    change bump 0 y = 1 at hy
    exact (congrArg (fun z : ℝ ↦ z * testMode y) hy).trans (one_mul _)
  have hz : testMode 0 = 1 := by simp [testMode]
  have hψ : ψ 0 = 1 := he.eq_of_nhds.trans hz
  have hΔ : Δ ψ 0 = -1 := by
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
    exact neg_eq_iff_eq_neg.mp ((congrFun testMode_laplacian 0).trans hz)
  have ht := greenReg_weak_bias hf hc
  simpa only [smul_eq_mul, hψ, hΔ, mul_neg_one] using ht

theorem mesh_on_entire_expanding_grid {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Cube ((n + 1) ^ 2),
      |meshNewton ((n + 1) ^ 2) (1 / ((n : ℝ) + 1)) finiteTest i -
        newton finiteTest (grid (1 / ((n : ℝ) + 1)) i)| < ε :=
  meshNewton_global_uniform (K := fun n : ℕ ↦ (n + 1) ^ 2) expanding_cube_parameters.1
    expanding_cube_parameters.2 finiteTest_C2.continuous finiteTest_compact hε

theorem full_period_norm :
    Tendsto (fun k ↦ (memLp_torusGridKernel (L := 1) one_pos k (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top (by norm_num)).toLp (torusGridKernel 1 k)) atTop
      (𝓝 ((memLp_torusGreen (L := 1) one_pos (p := 2) two_ne_zero ENNReal.ofNat_ne_top
        (by norm_num)).toLp (torusGreen 1))) :=
  torusGridKernel_tendsto_L2 one_pos

theorem center_grid_no_zero_mode :
    torusPotential (2 * π) (fun _ ↦ 7) = 0 := by
  funext x
  exact (show Tendsto (fun k ↦ torusSample (2 * π) k (fun _ ↦ 7) x) atTop (𝓝 0)
    by simp only [torusSample_const (show 0 < 2 * π by positivity)]; exact tendsto_const_nhds).limUnder_eq

theorem torus_cosine_response :
    (∫ y in periodCell (2 * π), torusGreen (2 * π) y * Real.cos (y 0)) = 1 := by
  have hp : 0 < 2 * π := by positivity
  have hm := periodMean_neg_laplacian hp testMode_periodic testMode_smooth
  rw [testMode_laplacian] at hm
  have he := torusGreen_neg_laplacian hp testMode_periodic (testMode_smooth.of_le (by norm_num))
  change (∫ y in periodCell (2 * π), torusGreen (2 * π) y * (-(Δ testMode)) y) =
    testMode 0 - periodMean (2 * π) testMode at he
  rw [testMode_laplacian, hm, sub_zero, show testMode 0 = 1 by simp [testMode]] at he
  exact he

theorem torus_inverse_mode : torusPotential (2 * π) testMode = testMode := by
  have hp : 0 < 2 * π := by positivity
  have hm := periodMean_neg_laplacian hp testMode_periodic testMode_smooth
  rw [testMode_laplacian] at hm
  have he := torusPotential_neg_laplacian hp testMode_periodic (testMode_smooth.of_le (by norm_num))
  simpa only [testMode_laplacian, periodNormalized, hm, ← Pi.zero_def, sub_zero] using he

theorem expanding_period_at_one :
    Tendsto (fun n : ℕ ↦ torusGreen ((n : ℝ) + 1) (testAxes 0)) atTop (𝓝 (1 / (4 * π))) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hx : testAxes 0 ≠ 0 := by
    intro hz
    have he := testAxes.orthonormal.norm_eq_one 0
    rw [hz, norm_zero] at he
    exact zero_ne_one he
  rw [← unit_distance_value 0]
  exact torusGreen_expanding_limit ht tendsto_const_nhds hx

theorem unit_period_singularity :
    Tendsto (fun y : R3 ↦ ‖y‖ * torusGreen 1 y) (𝓝[≠] 0) (𝓝 (1 / (4 * π))) :=
  torusGreen_pole_limit one_pos

theorem two_cube_L3_error :
    ¬ MemLp (torusGridKernel 1 1 - torusGreen 1) 3 (volume.restrict (periodCell 1)) :=
  torusGridKernel_not_L3 one_pos 1

open Asymptotics in
theorem unit_period_kernel_not_second_order :
    ¬ torusKernelError 1 =O[atTop] (fun k ↦ periodMesh 1 k ^ 2) :=
  torusKernelError_not_second_order one_pos

theorem finiteTest_expanding_inverse :
    Tendsto (fun L ↦ torusPotential L finiteTest 0) atTop (𝓝 (newton finiteTest 0)) :=
  torusPotential_tendsto_newton finiteTest_C2.continuous finiteTest_compact 0

theorem expanding_classical_response :
    Tendsto (fun L ↦ ∫ y in periodCell L, torusGreen L y * (-(Δ finiteTest y))) atTop (𝓝 1) := by
  rw [← finiteTest_response.2]
  exact torusGreen_pair_limit (laplacian_continuous finiteTest_C2).neg
    (laplacian_compact finiteTest_compact).neg

theorem imaginary_mode_response :
    Tendsto (fun k ↦ sampledPotentialComplex k (periodMesh (2 * π) k)
      (fun y ↦ testMode y • Complex.I)) atTop (𝓝 Complex.I) := by
  have hp : 0 < 2 * π := by positivity
  have ht := sampledPotentialComplex_torus_limit hp
    (f := fun y ↦ testMode y • Complex.I) (testMode_smooth.continuous.smul continuous_const)
  simp only [smul_smul, integral_smul_const] at ht
  have hu : (∫ y in periodCell (2 * π), torusGreen (2 * π) y * testMode y) = 1 :=
    torus_cosine_response
  rw [hu, one_smul] at ht
  exact ht

theorem classical_across_seam :
    Δ (periodicGreen 2) (testAxes 0) = 1 / 8 := by
  have hn : wrap 2 (testAxes 0) ≠ 0 := by
    intro he
    have hu := congrArg (fun z : R3 ↦ z 0) he
    change wrap 2 (testAxes 0) 0 = (0 : R3) 0 at hu
    rw [wrap_apply, PiLp.zero_apply, show testAxes 0 0 = 1 by simp [testAxes]] at hu
    norm_num at hu
  rw [(periodicGreen_classical (by norm_num : (0 : ℝ) < 2) hn).2]
  norm_num

theorem regular_curvature_on_diagonal :
    robinHessian (testAxes 0 + testAxes 1) (testAxes 0 + testAxes 1) = 2 / 3 := by
  simp only [map_add, add_apply]
  rw [robinHessian_diagonal, robinHessian_diagonal, robinHessian_mixed (by decide : (0 : Fin 3) ≠ 1),
    robinHessian_mixed (by decide : (1 : Fin 3) ≠ 0)]
  ring

theorem expanding_second_term_at_unit_distance :
    Tendsto (fun L : ℝ ↦ L ^ 3 * (torusGreen L (testAxes 0) - 1 / (4 * π) - robinConstant / L))
      atTop (𝓝 (1 / 6)) := by
  have hn : testAxes 0 ≠ 0 := norm_ne_zero_iff.mp
    ((testAxes.orthonormal.norm_eq_one 0).trans_ne one_ne_zero)
  simpa only [unit_distance_value, testAxes.orthonormal.norm_eq_one, one_pow] using
    torusGreen_expanding_second hn

theorem unit_bump_joint_rate :
    ∃ D E L₀ : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ 0 < L₀ ∧ ∀ k : ℕ, ∀ h : ℝ,
      0 < h → h ≤ 1 → L₀ ≤ ((k : ℝ) + 1) * h → ∀ i : Cube k,
      |meshNewton k h (bump 0) i - newton (bump 0) (grid h i)| ≤
        D * h ^ 2 + E / (((k : ℝ) + 1) * h) :=
  meshNewton_joint_rate (bump 0).contDiff (bump 0).hasCompactSupport

theorem unit_bump_corrected_rate :
    ∃ D E L₀ : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ 0 < L₀ ∧ ∀ k : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      L₀ ≤ ((k : ℝ) + 1) * h →
      |sampledPotential k h (bump 0) - (∫ y, green y * bump 0 y) -
        volumeCorrection (((k : ℝ) + 1) * h) (bump 0) 0| ≤
          D * h ^ 2 + E / (((k : ℝ) + 1) * h) ^ 5 :=
  sampledPotential_volume_expansion (bump 0).contDiff (bump 0).hasCompactSupport

open Asymptotics in
theorem one_period_exact_order :
    torusKernelError 1 =Θ[atTop] (fun k ↦ √(1 / ((k : ℝ) + 1))) :=
  torusKernelError_fixed_isTheta one_pos

theorem expanding_without_refining :
    ¬ Tendsto (fun k : ℕ ↦ torusKernelError ((k : ℝ) + 1) k) atTop (𝓝 0) := by
  have hp : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) + 1 := Eventually.of_forall fun _ ↦ by positivity
  intro ht
  have he := (torusKernelError_tendsto_iff (L := fun k : ℕ ↦ (k : ℝ) + 1) (k := id) hp).mp ht
  have hu (k : ℕ) : periodMesh ((k : ℝ) + 1) k = 1 := div_self (by positivity)
  simp only [id_eq, hu] at he
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)

theorem unit_axis_coulomb_error :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let h := 1 / ((n : ℝ) + 1)
      let L := (((n : ℝ) + 1) ^ 2 + 1) * h
      |scaledGreen h (axisNode n) - 1 / (4 * π)| ≤ C * h ^ 2 / (1 + h) ^ 3 + B / L := by
  obtain ⟨C, B, hc, hb, hu⟩ := scaledGreen_coulomb_bound
  refine ⟨C, B, hc, hb, ?_⟩
  intro n
  have he := hu ((n + 1) ^ 2) (1 / ((n : ℝ) + 1)) (by positivity) (axisNode n)
  rw [axisNode_location, unit_distance_value, testAxes.orthonormal.norm_eq_one] at he
  push_cast at he
  exact he

theorem two_cube_seam_identifies_neighbors :
    integerNode 1 (integerAxis 0) = integerNode 1 (-integerAxis 0) := by
  funext a
  fin_cases a <;> decide

theorem three_cube_keeps_neighbors_separate :
    integerNode 2 (integerAxis 0) ≠ integerNode 2 (-integerAxis 0) := by
  intro he
  exact (by decide : integerNode 2 (integerAxis 0) 0 ≠ integerNode 2 (-integerAxis 0) 0)
    (congrFun he 0)

theorem one_edge_energy_independent_check :
    dipoleEnergy (m := 1) 1 1 0 (after 0 0) = 7 / 48 := by
  rw [dipoleEnergy_one_edge (k := 1)]
  norm_num [width]

theorem one_edge_three_cube :
    dipoleEnergy (m := 2) 1 1 0 (after 2 0) = 13 / 81 := by
  rw [dipoleEnergy_one_edge (k := 2)]
  norm_num [width]

theorem source_mass_on_infinite_lattice :
    (∑ a, (2 * infiniteGreen 0 - infiniteGreen (integerAxis a) -
      infiniteGreen (-integerAxis a))) = 1 := by
  simpa only [integerLap, integerSource, ite_true, zero_add, zero_sub] using
    infiniteGreen_lap 0

theorem infinite_lattice_off_source :
    integerLap infiniteGreen ![1, -2, 3] = 0 := by
  rw [infiniteGreen_lap, integerSource, ite_eq_right]
  intro he
  have ht := congrFun he 0
  norm_num at ht

theorem neighbor_strictly_between :
    0 < infiniteGreen (integerAxis 2) ∧ infiniteGreen (integerAxis 2) < infiniteGreen 0 := by
  exact ⟨infiniteGreen_pos _, by linarith [infiniteGreen_neighbor_drop 2]⟩

theorem source_and_neighbor_positive :
    1 / 6 < infiniteGreen 0 ∧ infiniteGreen (integerAxis 0) = infiniteGreen 0 - 1 / 6 :=
  ⟨infiniteGreen_source_range.1, by linarith [infiniteGreen_neighbor_drop 0]⟩

theorem infinite_dipole_one_edge :
    infiniteDipole 2 3 (integerAxis 1) = 3 / 4 := by
  rw [infiniteDipole, infiniteGreen_neighbor_drop]
  norm_num

theorem unit_axis_infinite_subtraction :
    Tendsto (fun n : ℕ ↦ renormalizedDipole (1 / ((n : ℝ) + 1)) 1
      (center ((n + 1) ^ 2)) (axisNode n)) atTop (𝓝 (-(1 / (4 * π)))) := by
  have hx : testAxes 0 ≠ 0 := norm_ne_zero_iff.mp
    ((testAxes.orthonormal.norm_eq_one 0).trans_ne one_ne_zero)
  have he := renormalizedDipole_limit (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 1
    (fun n ↦ center ((n + 1) ^ 2)) axisNode hx (by
      simp only [displacement, sub_self, zero_add, axisNode_location]
      exact tendsto_const_nhds)
  simpa only [testAxes.orthonormal.norm_eq_one, one_pow, mul_one, neg_div] using he

theorem zero_length_has_no_raw_energy {k : ℕ} (p : Cube k) (h Q : ℝ) :
    dipoleEnergy (m := k) h Q p p = 0 := by
  rw [dipoleEnergy_offset, dipoleOffset, displacement, sub_add_cancel, integerOffset_center,
    sub_self, mul_zero]

theorem zero_length_still_subtracts_self {k : ℕ} (p : Cube k) {h : ℝ} (hh : 0 < h) :
    renormalizedDipole h 1 p p < 0 := by
  rw [renormalizedDipole, zero_length_has_no_raw_energy]
  have hp := infiniteGreen_pos 0
  exact sub_neg.mpr (by positivity)

theorem face_diagonal_correction :
    Tendsto (fun k ↦ width k ^ 3 * (finiteKernel k 0 - finiteKernel k ![1, -1, 0] -
      (infiniteGreen 0 - infiniteGreen ![1, -1, 0]))) atTop (𝓝 (-(1 : ℝ) / 3)) := by
  have he := finiteKernel_drop_correction ![1, -1, 0]
  have hu : ‖integerPoint ![1, -1, 0]‖ ^ 2 = 2 := by
    norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [hu, show -(2 : ℝ) / 6 = -1 / 3 by norm_num] at he
  exact he

theorem odd_width_centered_sample :
    paritySite 0 0 = 0 := by
  funext a
  rw [paritySite_centered, PiLp.zero_apply, Pi.zero_apply, Int.floor_eq_iff]
  norm_num

theorem even_width_corner_sample :
    paritySite 1 0 = fun _ ↦ 1 := by
  funext a
  norm_num [paritySite, parityShift]

theorem odd_width_error_coefficient :
    Tendsto (fun n : ℕ ↦ torusKernelError 1 (2 * n) / √(periodMesh 1 (2 * n)))
      atTop (𝓝 (errorCoefficient 0)) := by
  simpa only [parityIndex, Fin.val_zero, add_zero, id_eq] using
    torusKernelError_parity_limit (L := fun _ : ℕ ↦ 1) 0 tendsto_id
      (Eventually.of_forall fun _ ↦ one_pos)

theorem even_width_error_coefficient :
    Tendsto (fun n : ℕ ↦ torusKernelError 1 (2 * n + 1) / √(periodMesh 1 (2 * n + 1)))
      atTop (𝓝 (errorCoefficient 1)) :=
  torusKernelError_parity_limit (L := fun _ : ℕ ↦ 1) 1 tendsto_id
    (Eventually.of_forall fun _ ↦ one_pos)

theorem unit_period_ratio_oscillates (c : ℝ) :
    ¬ Tendsto (fun k ↦ torusKernelError 1 k / √(periodMesh 1 k)) atTop (𝓝 c) := by
  intro hc
  have he₀ := tendsto_nhds_unique odd_width_error_coefficient (hc.comp (parityIndex_tendsto 0))
  have he₁ := tendsto_nhds_unique even_width_error_coefficient (hc.comp (parityIndex_tendsto 1))
  exact errorCoefficient_strict.ne (he₀.trans he₁.symm)

theorem squared_error_changes_linearly_with_length (k : ℕ) :
    torusKernelError 4 k ^ 2 = 4 * torusKernelError 1 k ^ 2 := by
  have he := torusKernelError_dilation one_pos (by norm_num : (0 : ℝ) < 4) k
  rw [mul_one] at he
  rw [he, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)]

theorem unit_period_ratio_extrema :
    let ratio := fun k ↦ torusKernelError 1 k / √(periodMesh 1 k)
    0 < liminf ratio atTop ∧ liminf ratio atTop < limsup ratio atTop := by
  intro ratio
  have he := torusKernelError_extrema (L := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ one_pos)
  exact ⟨(errorCoefficient_pos 0).trans_eq he.1.symm,
    he.1.trans_lt (errorCoefficient_strict.trans_eq he.2.symm)⟩

theorem centered_unit_period_full_sequence :
    Tendsto (fun k ↦ centeredKernelError 1 k / √(periodMesh 1 k))
      atTop (𝓝 (errorCoefficient 0)) :=
  centeredKernelError_ratio_limit (P := fun _ ↦ 1) tendsto_id (Eventually.of_forall fun _ ↦ one_pos)

theorem centered_even_unit_period_improves :
    ∀ᶠ n in atTop, centeredKernelError 1 (2 * n + 1) < torusKernelError 1 (2 * n + 1) :=
  centeredKernelError_even_width_lt.mono fun _ hn ↦ hn 1 one_pos

theorem centered_odd_three_sites :
    centeredGridKernel 3 2 = torusGridKernel 3 2 :=
  centeredGridKernel_odd_width (by norm_num) 1

theorem two_cube_centered_origin : centeredGridKernel 2 1 0 = 29 / 192 := by
  have he := centeredGridKernel_node (by norm_num : (0 : ℝ) < 2) (center 1)
  have hz : wrap 2 0 = 0 := by
    ext a
    rw [wrap_apply, PiLp.zero_apply]
    norm_num
  rw [grid_center, hz, scaledGreen, show periodMesh 2 1 = 1 by norm_num [periodMesh], div_one] at he
  exact he.trans twoCube_diagonal

theorem two_cube_centered_seam :
    centeredGridKernel 2 1 (WithLp.toLp 2 fun _ ↦ (-1 : ℝ)) = -(11 / 192) := by
  let i : Cube 1 := fun _ ↦ 1
  have he := centeredGridKernel_node (by norm_num : (0 : ℝ) < 2) i
  have hs : wrap 2 (grid 1 i) = WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) := by
    ext a
    rw [wrap_apply, grid_apply]
    norm_num [i]
  rw [show periodMesh 2 1 = 1 by norm_num [periodMesh], hs, scaledGreen, div_one] at he
  exact he.trans twoCube_opposite

theorem two_cube_original_origin : torusGridKernel 2 1 0 = -(11 / 192) := by
  let i : Cube 1 := fun _ ↦ 1
  have hi : (0 : R3) - periodOffset 1 1 2 ∈ cell 1 i := by
    refine mem_cell.mpr fun a ↦ ?_
    norm_num [periodOffset, grid_apply, i]
  rw [torusGridKernel, periodField, show periodMesh 2 1 = 1 by norm_num [periodMesh],
    cellField_eq one_pos _ hi, scaledGreen, div_one]
  exact twoCube_opposite

theorem two_cube_centering_changes_origin :
    centeredGridKernel 2 1 0 - torusGridKernel 2 1 0 = 5 / 24 := by
  rw [two_cube_centered_origin, two_cube_original_origin]
  norm_num

theorem electric_two_units (a : Fin 3) :
    coulombField ((2 : ℝ) • testAxes a) a = 1 / (16 * π) := by
  rw [coulombField_dilation two_pos, coulombField_apply, testAxes.orthonormal.norm_eq_one]
  simp [testAxes]
  ring

theorem electric_mass_unit_ball :
    (∫ x in Metric.ball (0 : R3) 1, ‖coulombField x‖) = 1 :=
  integral_coulombField_norm_ball one_pos

theorem gauss_complex :
    let ψ : R3 → ℂ := fun x ↦ bump 0 x • Complex.I
    (∑ a, ∫ x, coulombField x a • (-along (axes a) ψ x)) = Complex.I := by
  intro ψ
  have hψ : ContDiff ℝ 1 ψ := (bump 0).contDiff.smul contDiff_const
  have hc : HasCompactSupport ψ := (bump 0).hasCompactSupport.smul_right
    (f' := fun _ ↦ Complex.I)
  rw [coulombField_gauss hψ hc]
  simp [ψ, bump_center]

/-- A compact Gauss test with no second derivative at the charge. -/
def fluxTest (x : R3) := bump 0 x * (1 + (x 0) ^ (3 / 2 : ℝ))

theorem fluxTest_C1 : ContDiff ℝ 1 fluxTest := by
  have hc : ContDiff ℝ (1 : ℕ) (fun x : R3 ↦ x 0) := by fun_prop
  have hr := hc.rpow_const_of_le (p := (3 / 2 : ℝ)) (by norm_num)
  exact (bump 0).contDiff.mul (contDiff_const.add hr)

theorem fluxTest_compact : HasCompactSupport fluxTest := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2)
  intro x hx
  rw [Metric.mem_closedBall]
  by_contra! h
  have he : bump 0 x = 0 := (bump 0).zero_of_le_dist h.le
  exact hx (by rw [fluxTest, he, zero_mul])

theorem fluxTest_value : fluxTest 0 = 1 := by
  simp [fluxTest, bump_center, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

theorem fractional_power_not_C2 :
    ¬ ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) 0 := by
  intro h
  have hd := h.derivWithin (m := 1) (by norm_num)
  rw [Real.deriv_rpow_const', show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hd
  have he : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 := by
    have hu : ContDiffAt ℝ 1 (fun t : ℝ ↦ (2 / 3 : ℝ) *
        (3 / 2 * t ^ (1 / 2 : ℝ))) 0 := contDiffAt_const.mul hd
    exact hu.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
  exact Real.not_differentiableAt_rpow_const_zero (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num) he.differentiableAt_one

theorem fluxTest_not_C2 : ¬ ContDiffAt ℝ 2 fluxTest 0 := by
  intro h
  have hs : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • testAxes 0) 0 := by fun_prop
  have hp : ContDiffAt ℝ 2 fluxTest ((0 : ℝ) • testAxes 0) := by simpa using h
  have hc : ContDiffAt ℝ 2 (fun t : ℝ ↦ fluxTest (t • testAxes 0) - 1) 0 :=
    (hp.comp 0 hs).sub contDiffAt_const
  apply fractional_power_not_C2
  apply hc.congr_of_eventuallyEq
  have he : Tendsto (fun t : ℝ ↦ t • testAxes 0) (𝓝 0) (𝓝 0) := by
    simpa using hs.continuousAt.tendsto
  filter_upwards [he.eventually (bump 0).eventuallyEq_one] with t ht
  change bump 0 (t • testAxes 0) = 1 at ht
  rw [fluxTest, ht]
  simp [testAxes]

theorem fluxTest_response :
    (∑ a, ∫ x, coulombField x a * (-along (axes a) fluxTest x)) = 1 :=
  (coulombField_gauss fluxTest_C1 fluxTest_compact).trans fluxTest_value

theorem fluxTest_link_response :
    Tendsto (fun n : ℕ ↦ ∑ a, sampledLink ((n + 1) ^ 2) (1 / ((n : ℝ) + 1))
      a (-along (axes a) fluxTest)) atTop (𝓝 1) := by
  have he := sampledLink_gauss (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 fluxTest_C1 fluxTest_compact
  rwa [fluxTest_value] at he

theorem point_outgoing_link {k : ℕ} (p : Cube k) (h : ℝ) (a : Fin 3) :
    electricLink h p p a = (1 - 1 / width k ^ 3) / 6 / h ^ 2 := by
  rw [electricLink_eq, dipoleOffset, displacement, sub_add_cancel, integerOffset_center,
    finiteEdge, zero_add, finiteKernel_neighbor_drop]

theorem single_site_link_zero (h : ℝ) (a : Fin 3) :
    electricLink (k := 0) h 0 0 a = 0 := by
  rw [point_outgoing_link]
  norm_num [width]

theorem two_cube_outgoing_link (h : ℝ) :
    electricLink (k := 1) h 0 0 0 = 7 / 48 / h ^ 2 := by
  rw [electricLink, electro, neg_sub]
  change (chargeGreen (m := 1) 0 0 - chargeGreen (m := 1) 0 (after 0 0)) / h ^ 2 = _
  rw [twoCube_diagonal, twoCube_adjacent]
  ring

theorem two_cube_reverse_link :
    electricLink (k := 1) 1 0 (after (n := side 1) 0 0) 0 = -(7 / 48) := by
  rw [electricLink, electro, neg_sub, show after (n := side 1) 0 (after 0 0) = 0 by decide]
  change (chargeGreen (m := 1) 0 (after 0 0) - chargeGreen (m := 1) 0 0) / 1 ^ 2 = _
  rw [twoCube_diagonal, twoCube_adjacent]
  norm_num

theorem electric_L1_with_pole :
    let S := Metric.closedBall (0 : R3) 1
    Tendsto (fun n : ℕ ↦ ((memLp_cellElectric ((n + 1) ^ 2)
      (1 / ((n : ℝ) + 1)) 1).restrict S).toLp _) atTop
      (𝓝 ((memLp_coulombField_compact (isCompact_closedBall (0 : R3) 1)
        (p := 1) one_ne_zero ENNReal.one_ne_top (by norm_num)).toLp coulombField)) := by
  intro S
  exact cellElectric_tendsto_L1 (k := fun n : ℕ ↦ (n + 1) ^ 2)
    expanding_cube_parameters.1 expanding_cube_parameters.2 (isCompact_closedBall _ _)

open scoped ENNReal in
theorem electric_critical_power (k : ℕ) (h : ℝ) :
    ¬ MemLp (cellElectric k h - coulombField) (3 / 2 : ℝ≥0∞)
      (volume.restrict (Metric.ball (0 : R3) 1)) := by
  rw [cellElectric_memLp_iff one_pos (by norm_num) (by finiteness)]
  norm_num

theorem electric_distribution_gauss :
    Tendsto (fun n : ℕ ↦ ∑ a, Distribution.lineDerivCLM (k := 0) (n := 1) (axes a)
      (linkDistribution ⊤ 0 ((n + 1) ^ 2) (1 / ((n : ℝ) + 1)) a)) atTop
      (𝓝 (Distribution.delta (0 : R3))) :=
  tendsto_divergence_linkDistribution (k := fun n : ℕ ↦ (n + 1) ^ 2)
    ⊤ expanding_cube_parameters.1 expanding_cube_parameters.2

abbrev diagK (n : ℕ) := (n + 1) ^ 2

def diagH (n : ℕ) := 1 / ((n : ℝ) + 1)

def diagPole (n : ℕ) := center (diagK n)

theorem diag_volume_bias :
    Tendsto (fun n ↦ (diagH n * (width (diagK n) * diagH n) ^ 3)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine Tendsto.inv_tendsto_atTop
    (tendsto_atTop_mono ?_ ((tendsto_pow_atTop (n := 2) (by decide)).comp ht))
  intro n
  have he : (n : ℝ) + 1 ≤ width (diagK n) * diagH n := by
    unfold width diagK diagH
    push_cast
    field_simp
    linarith
  calc
    _ = diagH n * ((n : ℝ) + 1) ^ 3 := by
      rw [Function.comp_apply, diagH]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
      (by unfold diagH; positivity)

theorem axisNode_displacement (n : ℕ) :
    grid (diagH n) (displacement (diagPole n) (axisNode n)) = testAxes 0 := by
  simp only [displacement, diagPole, diagK, sub_self, zero_add, diagH, axisNode_location]

theorem axisNode_outgoing_limit :
    Tendsto (fun n ↦ electricLink (diagH n) (diagPole n) (axisNode n) 0)
      atTop (𝓝 (1 / (4 * π))) := by
  have hx : testAxes 0 ≠ 0 := norm_ne_zero_iff.mp
    ((testAxes.orthonormal.norm_eq_one 0).trans_ne one_ne_zero)
  have he := electricLink_tendsto (k := diagK) (h := diagH)
    expanding_cube_parameters.1 expanding_cube_parameters.2 diagPole axisNode hx (by
      simp only [axisNode_displacement]
      exact tendsto_const_nhds) 0
  rw [coulombField_apply, testAxes.orthonormal.norm_eq_one] at he
  simpa [testAxes] using he

theorem axisNode_longitudinal_bias :
    Tendsto (fun n ↦ (electricLink (diagH n) (diagPole n) (axisNode n) 0 -
      1 / (4 * π)) / diagH n) atTop (𝓝 (-(1 / (4 * π)))) := by
  have hx : testAxes 0 ≠ 0 := norm_ne_zero_iff.mp
    ((testAxes.orthonormal.norm_eq_one 0).trans_ne one_ne_zero)
  have he := electricLink_vertex_bias (k := diagK) (h := diagH)
    expanding_cube_parameters.1 expanding_cube_parameters.2 diag_volume_bias diagPole axisNode hx (by
      simp only [axisNode_displacement]
      exact tendsto_const_nhds) 0
  simp only [axisNode_displacement, coulombField_apply, testAxes.orthonormal.norm_eq_one,
    show testAxes 0 0 = 1 by simp [testAxes], one_pow, mul_one, mul_zero, zero_div, sub_zero] at he
  convert he using 2
  ring

theorem axisNode_transverse_bias :
    Tendsto (fun n ↦ electricLink (diagH n) (diagPole n) (axisNode n) 1 / diagH n)
      atTop (𝓝 (1 / (8 * π))) := by
  have hx : testAxes 0 ≠ 0 := norm_ne_zero_iff.mp
    ((testAxes.orthonormal.norm_eq_one 0).trans_ne one_ne_zero)
  have he := electricLink_vertex_bias (k := diagK) (h := diagH)
    expanding_cube_parameters.1 expanding_cube_parameters.2 diag_volume_bias diagPole axisNode hx (by
      simp only [axisNode_displacement]
      exact tendsto_const_nhds) 1
  simpa only [axisNode_displacement, coulombField_apply, testAxes.orthonormal.norm_eq_one,
    show testAxes 0 1 = 0 by simp [testAxes], one_pow, mul_one, mul_zero, zero_div, sub_zero,
    zero_pow (by decide : 2 ≠ 0)] using he

theorem axisNode_vertex_counterexample :
    ¬ (fun n ↦ electricLink (diagH n) (diagPole n) (axisNode n) 1) =O[atTop]
      fun n ↦ diagH n ^ 2 := by
  have hx : testAxes 0 ≠ 0 := norm_ne_zero_iff.mp
    ((testAxes.orthonormal.norm_eq_one 0).trans_ne one_ne_zero)
  have hv : testAxes 0 1 = 0 := by simp [testAxes]
  have he := electricLink_vertex_not_second_order (k := diagK) (h := diagH)
    expanding_cube_parameters.1 expanding_cube_parameters.2 diag_volume_bias diagPole axisNode hx (by
      simp only [axisNode_displacement]
      exact tendsto_const_nhds) 1 (by
      rw [testAxes.orthonormal.norm_eq_one, hv]
      norm_num)
  simpa only [axisNode_displacement, coulombField_apply, hv, zero_div, sub_zero] using he

theorem one_cube_diagonal : pointGreen 0 (center 0) = 0 := by
  have he : (∑ i : Cube 0, pointGreen 0 i) = 0 := chargeGreen_zero_mean (m := 0) (center 0)
  rw [Finset.sum_eq_single (center 0)] at he
  · exact he
  · intro i _ hi
    exact (hi (by funext a; exact Fin.eq_zero _)).elim
  · simp

theorem two_grid_first_sample : twoGridSample 0 (center 0) = -(29 / 192) := by
  rw [twoGridSample, one_cube_diagonal, integerOffset_center, finiteKernel, integerNode_zero,
    show twiceIndex 0 = 1 by decide, show pointGreen 1 (center 1) = 29 / 192 from twoCube_diagonal]
  norm_num [width]

theorem two_grid_depth_transition :
    recoveryDepth 0 = 0 ∧ recoveryDepth 1 = 1 ∧ recoveryDepth 2 = 2 ∧ recoveryDepth 3 = 2 := by
  decide

theorem first_regular_part (x : R3) : twoGridRegular 0 x = -(29 / 96) := by
  rw [twoGridRegular, two_grid_depth_transition.1, recoverRegular, two_grid_first_sample]
  norm_num

theorem first_reconstruction (x : R3) : twoGridKernel 1 0 x = green x - 29 / 96 := by
  rw [twoGridKernel, first_regular_part]
  ring

theorem first_reconstruction_pole : twoGridKernel 1 0 0 = -(29 / 96) := by
  rw [first_reconstruction]
  simp [green]

theorem two_grid_critical_index (k : ℕ) :
    MemLp (twoGridKernel 1 k - torusGreen 1) ⊤ (volume.restrict (periodCell 1)) ∧
      ¬ MemLp (twoGridKernel 1 k) 3 (volume.restrict (periodCell 1)) := by
  refine ⟨memLp_twoGridKernel_error one_pos k _, ?_⟩
  rw [memLp_twoGridKernel_iff one_pos k (by norm_num) (by norm_num)]
  norm_num

theorem exact_L2_cosine :
    ⇑(torusInverseL2 (show 0 < 2 * π by positivity)
      ((memLp_period_continuous (2 * π) testMode_smooth.continuous).toLp testMode)) = testMode := by
  rw [torusInverseL2_eq _ testMode_periodic testMode_smooth.continuous, torus_inverse_mode]

theorem exact_L2_constant :
    ⇑(torusInverseL2 (show 0 < 2 * π by positivity)
      ((memLp_period_continuous (2 * π) continuous_const).toLp (fun _ ↦ 7))) = (0 : R3 → ℝ) := by
  rw [torusInverseL2_eq _ (show cubePeriodic (2 * π) (fun _ ↦ (7 : ℝ)) from fun _ _ ↦ rfl)
    continuous_const, center_grid_no_zero_mode]

theorem normalized_L2_constant (k : ℕ) :
    normalizedTwoGrid one_pos k ((memLp_period_continuous 1 continuous_const).toLp (fun _ ↦ 7)) = 0 :=
  normalizedTwoGrid_constant one_pos k 7 _

theorem two_grid_uniform_operator_unit :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
      ‖normalizedTwoGrid one_pos k - torusInverseL2 one_pos‖ ≤ B / width k ^ 2 := by
  obtain ⟨B, hb, hB⟩ := normalizedTwoGrid_rate
  refine ⟨B, hb, fun k ↦ ?_⟩
  simpa only [one_pow, sqrt_one, div_one, show periodMesh 1 k = 1 / width k from rfl,
    div_pow, mul_one_div] using hB 1 one_pos k

theorem raw_unit_operator_no_second_order :
    ¬ (fun k ↦ ‖rawKernelResponse one_pos k - torusInverseL2 one_pos‖) =O[atTop]
      (fun k ↦ periodMesh 1 k ^ 2) :=
  rawKernelResponse_not_second_order one_pos

def squareWave (x : R3) : ℝ := if 0 ≤ testMode x then 1 else -1

theorem squareWave_L2 : MemLp squareWave 2 (volume.restrict (periodCell (2 * π))) := by
  have : IsFiniteMeasure (volume.restrict (periodCell (2 * π))) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hm : Measurable squareWave := measurable_const.ite
    (measurableSet_le measurable_const testMode_smooth.continuous.measurable) measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with x
  unfold squareWave
  split <;> simp

theorem squareWave_cosine_moment :
    (∫ y in periodCell (2 * π), torusInverseL2 (show 0 < 2 * π by positivity)
      (squareWave_L2.toLp squareWave) y * testMode y) =
      ∫ y in periodCell (2 * π), |testMode y| := by
  have hL : 0 < 2 * π := by positivity
  have : IsFiniteMeasure (volume.restrict (periodCell (2 * π))) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_periodCell]; finiteness)
  have hm := periodMean_neg_laplacian hL testMode_periodic testMode_smooth
  rw [testMode_laplacian] at hm
  have he := torusInverseL2_weak hL squareWave_L2 testMode_periodic
    (testMode_smooth.of_le (by norm_num))
  rw [periodNormalized_pair hL (squareWave_L2.integrable (by norm_num)) testMode_smooth.continuous,
    periodNormalized, hm] at he
  have hv (x : R3) : -(Δ testMode x) = testMode x := congrFun testMode_laplacian x
  simp only [hv, Pi.sub_apply, sub_zero] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  unfold squareWave
  split
  · rename_i h
    rw [one_mul, abs_of_nonneg h]
  · rename_i h
    rw [neg_one_mul, abs_of_neg (not_le.mp h)]

theorem squareWave_cosine_positive :
    0 < ∫ y in periodCell (2 * π), torusInverseL2 (show 0 < 2 * π by positivity)
      (squareWave_L2.toLp squareWave) y * testMode y := by
  rw [squareWave_cosine_moment]
  refine (integral_nonneg (fun _ ↦ abs_nonneg _)).lt_of_ne ?_
  intro hn
  have hi := periodCell_integrable (show 0 < 2 * π by positivity) testMode_smooth.continuous.abs
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hi).mp hn.symm
  have he : (∫ y in periodCell (2 * π), torusGreen (2 * π) y * Real.cos (y 0)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with y hy
    change torusGreen (2 * π) y * testMode y = 0
    rw [abs_eq_zero.mp hy, mul_zero]
  exact one_ne_zero (torus_cosine_response.symm.trans he)

theorem unit_shift_square (a : Fin 3) :
    Integrable (fun y ↦ (green (y + axes a) - green y) ^ 2) volume ∧
      (∫ y, (green (y + axes a) - green y) ^ 2) ≤ 9 / (2 * π) := by
  simpa only [axes.orthonormal.norm_eq_one, mul_one] using green_shift_square (axes a)

theorem one_site_solve_zero (z : periodL2 1) : momentSolve one_pos 0 z = 0 := by
  have he := momentSolve_zero_mean one_pos 0 z
  rw [Finset.sum_eq_single (center 0)] at he
  · funext i
    rw [show i = center 0 by funext a; exact Fin.eq_zero _, he]
    rfl
  · intro j _ hj
    exact (hj (by funext a; exact Fin.eq_zero _)).elim
  · simp

theorem unit_constant_solve (k : ℕ) :
    momentSolve one_pos k (periodClass 1 (continuous_const (y := 7))) = 0 :=
  momentSolve_constant one_pos k 7

theorem unit_constant_integrals (k : ℕ) :
    (∫ x in periodCell 1, momentInverse one_pos k
      (periodClass 1 (continuous_const (y := 7))) x) = 0 ∧
    uniformMomentInverse one_pos k (periodClass 1 (continuous_const (y := 7))) = 0 := by
  refine ⟨momentInverse_zero_mean _ _ _, ?_⟩
  rw [uniformMomentInverse, ContinuousLinearMap.comp_apply, unit_constant_solve, map_zero]

theorem two_cube_grid_inverse : gridInverse 1 1 (siteCharge (n := side 1) 0) = pointGreen 1 := by
  have he : gridNormalized (k := 1) (siteCharge (n := side 1) 0) = neutralPoint (n := side 1) 0 := by
    funext i
    rw [gridNormalized, gridAverage, sum_siteCharge]
    rfl
  funext i
  rw [gridInverse_seed, he, one_pow, one_mul]
  rfl

theorem two_cube_affine_averages :
    let b := gridInverse 1 1 (siteCharge (n := side 1) 0)
    let w := tileAverage 2 1 (affineReconstruction (show 0 < (2 : ℝ) by norm_num) 1 b)
    w (center 1) = 29 / 192 ∧ w (fun _ ↦ 1) = -(11 / 192) := by
  dsimp only
  rw [tileAverage_reconstruction, two_cube_grid_inverse]
  exact ⟨twoCube_diagonal, twoCube_opposite⟩

theorem two_cube_point_sample (r : ℝ) (hr : 0 < r) (hs : r < 1 / 2) :
    meshNewton 1 1 (samplingBump 2 r) (center 1) = 29 / 192 := by
  have he : periodMesh 2 1 = 1 := by norm_num [periodMesh]
  have ht := meshNewton_samplingBump (k := 1) (by norm_num : (0 : ℝ) < 2) hr
    (by linarith) (by rw [he]; linarith)
  rw [he, one_pow, mul_one] at ht
  exact ht.trans twoCube_diagonal

theorem two_cube_no_point_bound (C : ℝ) :
    ∃ f : R3 → ℝ, cubePeriodic 2 f ∧ ContDiff ℝ 4 f ∧
      ∃ hf : MemLp f 2 (volume.restrict (periodCell 2)),
        C * ‖hf.toLp f‖ < |meshNewton 1 1 f (center 1)| := by
  simpa only [show periodMesh 2 1 = 1 by norm_num [periodMesh]] using
    meshNewton_no_L2_bound (k := 1) (by norm_num : (0 : ℝ) < 2) (by decide) C

theorem first_alias_is_cosine : aliasMode (2 * π) = testMode := by
  funext x
  rw [aliasMode, phaseCoordinate, meshFrequency, div_self (by positivity), one_smul]
  rfl

theorem first_alias_error :
    let hL : 0 < 2 * π := by positivity
    let z := aliasUnit (2 * π) 0
    ‖z‖ = 1 ∧ momentSource hL 0 z = 0 ∧
      ‖momentInverse hL 0 z - volumeInverse hL z‖ = 1 := by
  intro hL z
  refine ⟨aliasUnit_norm hL _, momentSource_alias hL _, ?_⟩
  unfold z
  rw [momentInverse_alias, zero_sub, norm_neg, aliasUnit_inverse_norm, periodMesh]
  norm_num
  field_simp
  norm_num

theorem second_alias_error :
    let hL : 0 < 2 * π := by positivity
    let z := aliasUnit (2 * π) 1
    ‖z‖ = 1 ∧ momentSource hL 1 z = 0 ∧
      ‖momentInverse hL 1 z - volumeInverse hL z‖ = 1 / 4 := by
  intro hL z
  refine ⟨aliasUnit_norm hL _, momentSource_alias hL _, ?_⟩
  unfold z
  rw [momentInverse_alias, zero_sub, norm_neg, aliasUnit_inverse_norm, periodMesh]
  norm_num
  field_simp

def squareWaveClass := squareWave_L2.toLp squareWave

def squareWavePair := periodPair (memLp_period_continuous (2 * π) testMode_smooth.continuous)

theorem squareWave_pair_positive :
    0 < squareWavePair (volumeInverse (show 0 < 2 * π by positivity) squareWaveClass) := by
  rw [volumeInverse, ContinuousLinearMap.comp_apply, periodRestrict_eq,
    squareWavePair, (periodPair_integral _ _).2]
  simp_rw [mul_comm (testMode _)]
  exact squareWave_cosine_positive

theorem squareWave_resolved :
    ∀ᶠ k in atTop, 0 < squareWavePair
      (momentInverse (show 0 < 2 * π by positivity) k squareWaveClass) := by
  let L := 2 * π
  have hL : 0 < L := by unfold L; positivity
  have hc : Continuous (fun T : periodL2 L →L[ℝ] periodL2 L ↦ squareWavePair (T squareWaveClass)) :=
    by fun_prop
  have ht := (hc.tendsto _).comp (momentInverse_tendsto hL)
  exact ht.eventually (lt_mem_nhds squareWave_pair_positive)

theorem squareWave_solve_nonzero :
    ∀ᶠ k in atTop, momentSolve (show 0 < 2 * π by positivity) k squareWaveClass ≠ 0 := by
  filter_upwards [squareWave_resolved] with k hk
  intro hz
  rw [momentInverse, ContinuousLinearMap.comp_apply, hz, map_zero, map_zero] at hk
  exact lt_irrefl _ hk

theorem squareWave_uniform_convergence :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ periodCell (2 * π),
      |momentProfile (show 0 < 2 * π by positivity) k squareWaveClass x -
        torusInverseL2 (show 0 < 2 * π by positivity) squareWaveClass x| < ε := by
  intro ε hε
  obtain ⟨B, _, hB⟩ := momentProfile_rate
  have ht := ((periodMesh_tendsto (2 * π)).sqrt.const_mul B).mul_const ‖squareWaveClass‖
  rw [Real.sqrt_zero, mul_zero, zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk
  intro x hx
  exact (hB _ (by positivity) k squareWaveClass x hx).trans_lt hk

theorem unit_affine_midpoint (b : Cube 1 → ℝ) :
    midpointDefect (affineProfile 2 1 b) (centralTilePoint 2 1) ((1 / 4 : ℝ) • axes 0) = 0 := by
  have hL : (0 : ℝ) < 2 := by norm_num
  have he : periodMesh 2 1 = 1 := by norm_num [periodMesh]
  let x := centralTilePoint 2 1
  let v := (1 / 4 : ℝ) • axes 0
  have hv : ‖v‖ = 1 / 4 := by
    unfold v
    rw [norm_smul, axes.orthonormal.norm_eq_one, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_one]
  have ht : Metric.ball x (1 / 2) ⊆ periodTile 2 (center 1) :=
    (show Metric.ball x (1 / 2) ⊆ interior (periodTile 2 (center 1)) by
      simpa only [he] using centralTilePoint_ball 2 1).trans interior_subset
  have hx : x ∈ periodTile 2 (center 1) := ht (Metric.mem_ball_self (by norm_num))
  have hp : x + v ∈ periodTile 2 (center 1) := ht (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv]; norm_num)
  have hm : x - v ∈ periodTile 2 (center 1) := ht (by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, hv]; norm_num)
  change midpointDefect _ x v = _
  rw [midpointDefect, affineProfile_tile hL hx, affineProfile_tile hL hp, affineProfile_tile hL hm]
  exact affineOnTile_midpoint 2 b (center 1) x v

theorem unit_moment_operator_comparison :
    (∀ k : ℕ, ‖momentInverse one_pos k - volumeInverse one_pos‖ ≤ 693 / width k ^ 2) ∧
      ¬ (fun k ↦ ‖uniformMomentInverse one_pos k - uniformInverse one_pos‖) =O[atTop]
        periodMesh 1 := by
  refine ⟨fun k ↦ ?_, uniformMomentInverse_not_first_order one_pos⟩
  simpa only [show periodMesh 1 k = 1 / width k from rfl, div_pow, one_pow, mul_one_div]
    using momentInverse_rate one_pos k

def octant := tileProbe 2 (center 1)

theorem octant_L2 : MemLp octant 2 (volume.restrict (periodCell 2)) :=
  tileProbe_memLp 2 (center 1)

theorem octant_mass : (∫ y in periodCell 2, octant y) = 1 := by
  have hL : (0 : ℝ) < 2 := by norm_num
  rw [octant, tileProbe, setIntegral_indicator (measurableSet_periodTile _ _),
    Set.inter_eq_self_of_subset_right (periodTile_subset hL _), setIntegral_const,
    volumeReal_periodTile hL, smul_eq_mul]
  norm_num [periodMesh]

theorem octant_every_resolution (k : ℕ) :
    let hL : (0 : ℝ) < 2 := by norm_num
    let b := momentSource hL k (octant_L2.toLp octant)
    (periodMesh 2 k ^ 3 * ∑ i, b i) = 1 ∧ gridAverage b = 1 / 8 ∧
      ∀ i, 0 ≤ b i := by
  intro hL b
  refine ⟨(momentSource_mass hL k octant_L2).trans octant_mass, ?_, ?_⟩
  · unfold b
    rw [momentSource_average hL k octant_L2, periodMean, octant_mass]
    norm_num
  · intro i
    refine momentSource_nonneg hL ?_ i
    filter_upwards [octant_L2.coeFn_toLp] with y hy
    rw [hy, octant, tileProbe]
    by_cases h : y ∈ periodTile 2 (center 1) <;> simp [h]

theorem octant_every_equation (k : ℕ) (i : Cube k) :
    let hL : (0 : ℝ) < 2 := by norm_num
    let z := octant_L2.toLp octant
    lap (n := side k) (momentSolve hL k z) i =
      periodMesh 2 k ^ 2 * (momentSource hL k z i - 1 / 8) := by
  intro hL z
  unfold z
  rw [momentSolve_lap hL octant_L2, periodMean, octant_mass]
  norm_num

theorem octant_single_moment :
    momentSource (show (0 : ℝ) < 2 by norm_num) 0 (octant_L2.toLp octant) (center 0) = 1 / 8 := by
  have he := (octant_every_resolution 0).2.1
  dsimp only [gridAverage] at he
  rw [Finset.sum_eq_single (center 0)] at he
  · simpa only [cube_card, zero_add, one_pow, Nat.cast_one, div_one] using he
  · intro j _ hj
    exact (hj (by funext a; exact Fin.eq_zero _)).elim
  · simp

theorem octant_eight_weights :
    ∀ᵐ y ∂volume.restrict (periodCell 2),
      (∑ i : Cube 1, momentWeight (show (0 : ℝ) < 2 by norm_num) i y) = 1 ∧
      ∀ i : Cube 1, 0 ≤ momentWeight (show (0 : ℝ) < 2 by norm_num) i y ∧
        momentWeight (show (0 : ℝ) < 2 by norm_num) i y ≤ 1 :=
  momentWeight_partition (by norm_num) 1

end SeedCore.V5.B8Delta.Tests

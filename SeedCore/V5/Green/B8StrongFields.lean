import SeedCore.V5.Green.B8Channels
import SeedCore.V5.Green.B8Recovery

/-!
Physical torus limit in L², derived from the components of a single
state at an actual clock tick. The mesh threshold is common to all
channels, both signs of the step, and all admissible n and t.
-/
set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B8Energy

open SeedCore.L0_Seed
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L3_LatticeHodge SeedCore.L5_DiracMaxwellPhysics
open SeedCore.L5_DiscreteIntegrator
open SeedCore.L6_UnifiedGates SeedCore.L6_UnifiedGatesV2
open SeedCore.L6_FourierSymbols.Fourier SeedCore.L6_LinearContinuum.Fourier
open SeedCore.L6_LinearGauss.Fourier SeedCore.V5.B8Time
open Filter Topology
open scoped RealInnerProductSpace

open B8Green (KernelSpace ThreeTorus torusMeasure)
open B8Multiplier (F parseval)
open MeasureTheory UnitAddTorus

local instance measure_B8StrongFields : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8StrongFields : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


variable {N n : ℕ} {t c T : ℝ} {w : Data3}

theorem finite_grid (N : ℕ) (s : State (uniformDims N)) : Energy (recover N s) := by
  apply summable_of_ne_finset_zero (s := band N)
  intro k hk
  simp [recover,hk]

theorem finite_limit (hw : FiniteEnergy w) (m s : ℝ) : Energy (exactSeq m w s) := by
  have hh : Summable (fun k => raw w k ^ 2) := hw
  refine energy_of_bound (b := fun k => window 0 |s| * raw w k) ?_
    (target_bound (c := 0) (by norm_num) le_rfl _ _)
  simpa only [mul_pow] using hh.mul_left (window 0 |s| ^2)

def interpolant (N : ℕ) (s : State (uniformDims N)) (q : Channel) : KernelSpace :=
  realize (finite_grid N s) q

def solution (hw : FiniteEnergy w) (m s : ℝ) (q : Channel) : KernelSpace :=
  realize (finite_limit hw m s) q

theorem physical_coeff (hw : FiniteEnergy w) (m s : ℝ) (q : Channel) (k : K) :
    mFourierCoeff (solution hw m s q) k = component q (exactSeq m w s k) := by
  rw [← mFourierBasis_repr]
  exact realize_coeff _ _ _

theorem numerical_coeff (hr : RealData w) (m r t : ℝ) (N n : ℕ) (q : Channel) (k : K) :
    mFourierCoeff (interpolant N (scheme m r N w t n) q) k =
      component q (approx m r N w t n k) := by
  rw [← mFourierBasis_repr, ← recovery hr]
  exact realize_coeff _ _ _

theorem comparison (hw : FiniteEnergy w) (hr : RealData w) (m r : ℝ) (q : Channel)
    {f : K → ℝ} (hf : Summable (fun k => f k ^2))
    (h : ∀ k, ‖approx m r N w t n k - exactSeq m w (n*t) k‖ ≤ f k) :
    ‖interpolant N (scheme m r N w t n) q - solution hw m (n*t) q‖^2 ≤
      ∑' k, f k^2 := by
  refine hasSum_le ?_ (realize_difference _ _ q) hf.hasSum
  intro k
  rw [recovery hr]
  exact pow_le_pow_left₀ (norm_nonneg _) ((component_bound _ _).trans (h k)) 2

theorem strong (hw : FiniteEnergy w) (hr : RealData w) (m r c : ℝ) (ht : 0 ≤ T)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ t : ℝ, CFL c N t → ∀ n : ℕ, n * |t| ≤ T →
      ∀ q : Channel, ‖interpolant N (scheme m r N w t n) q - solution hw m (n*t) q‖ < ε := by
  filter_upwards [(env_sum (p := 2) hw (by decide) m r c ht).eventually
    (gt_mem_nhds (pow_pos he 2))] with N hN
  intro t hc n hn q
  have hh : Summable (fun k => raw w k ^ 2) := hw
  have hs : Summable (fun k => envelope w m r c T N k ^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
      (hh.mul_left ((2*window c T)^2))
    intro k
    rw [← mul_pow]
    exact pow_le_pow_left₀ (env_pos _ _ _ _ ht N k) (min_le_left _ _) 2
  exact (sq_lt_sq₀ (norm_nonneg _) he.le).mp
    ((comparison hw hr m r q hs (env_control hc hn w m r)).trans_lt hN)

def ThreeDerivatives (w : Data3) := Summable (fun k => weight3 w k ^ 2)

theorem ThreeDerivatives.finite (h : ThreeDerivatives w) : FiniteEnergy w := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h
  exact le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

theorem regular_order (hs : ThreeDerivatives w) (hr : RealData w)
    (h : CFL c N t) (hn : (n:ℝ) * |t| ≤ T) (m r : ℝ) (q : Channel) :
    ‖interpolant N (scheme m r N w t n) q - solution hs.finite m (n*t) q‖ ≤
      constant m r c T * loss r N t * Real.sqrt (∑' k, weight3 w k^2) := by
  have ht := (abs_nonneg _).trans (clock hn)
  have hc := constant_nonneg m r c ht
  have hd := loss_nonneg r N t
  have hm := hs.finite
  unfold ThreeDerivatives at hs
  have hh := hs.mul_left ((constant m r c T * loss r N t)^2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),← tsum_mul_left]
  simp_rw [← mul_pow] at hh ⊢
  exact comparison hm hr m r q hh (projected_order h hn m r w)

end SeedCore.V5.B8Energy

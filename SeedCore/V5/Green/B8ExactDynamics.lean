import SeedCore.V5.Green.B8StrongFields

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

/-!
Modewise weak dynamics, uniqueness and strong continuity in L².
No derivative of a raw L² representative at a point is used.
-/

open B8Green (KernelSpace ThreeTorus torusMeasure)
open B8Multiplier (F parseval)
open MeasureTheory UnitAddTorus

local instance measure_B8ExactDynamics : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8ExactDynamics : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


def Modes (m : ℝ) (w : Data3) (z : ℝ → Data3) : Prop :=
  z 0 = w ∧ ∀ k s,
    HasDerivAt (fun t => (z t k).1) (dGen m (freq k) (z s k).1) s ∧
    HasDerivAt (fun t => (z t k).2) (mGen (freq k) (z s k).2) s

def exactPath (m : ℝ) (w : Data3) (s : ℝ) (k : K) := exactState m k (w k) s

theorem solves (m : ℝ) (w : Data3) : Modes m w (exactPath m w) := by
  refine ⟨?_,fun k s => ⟨flow_deriv _ _ _,flow_deriv _ _ _⟩⟩
  funext k
  simp [exactPath,exactState]

theorem unique (m : ℝ) (w : Data3) : ∃! z, Modes m w z := by
  refine ⟨exactPath m w,solves m w,?_⟩
  rintro z ⟨h0,h⟩
  funext t k
  have ha := ODE_solution_unique_univ (v := fun _ => dGen m (freq k))
    (s := fun _ => Set.univ) (f := fun s => (z s k).1)
    (g := fun s => (exactPath m w s k).1)
    (fun _ => (dGen m (freq k)).lipschitzWith.lipschitzOnWith)
    (fun s => ⟨(h k s).1,Set.mem_univ _⟩)
    (fun s => ⟨((solves m w).2 k s).1,Set.mem_univ _⟩)
    (t₀ := 0) (by rw [h0,(solves m w).1])
  have hb := ODE_solution_unique_univ (v := fun _ => mGen (freq k))
    (s := fun _ => Set.univ) (f := fun s => (z s k).2)
    (g := fun s => (exactPath m w s k).2)
    (fun _ => (mGen (freq k)).lipschitzWith.lipschitzOnWith)
    (fun s => ⟨(h k s).2,Set.mem_univ _⟩)
    (fun s => ⟨((solves m w).2 k s).2,Set.mem_univ _⟩)
    (t₀ := 0) (by rw [h0,(solves m w).1])
  exact Prod.ext (congrFun ha t) (congrFun hb t)

theorem exact_continuous (m : ℝ) (w : Data3) (k : K) :
    Continuous (fun t => exactSeq m w t k) := by
  have hu := flow_continuous (dGen m (freq k)) (w k).1
  have hv := flow_continuous (mGen (freq k)) (w k).2
  exact hu.prodMk (hv.fst.prodMk ((transport (freq k)).continuous.comp hv))

theorem solution_continuous {w : Data3} (hw : FiniteEnergy w) (m : ℝ) (q : Channel) :
    Continuous (fun t => solution hw m t q) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  let T := |s| + 1
  have hs : |s| < T := by unfold T; linarith
  have hc : 3*(0:ℝ)^2 < 1 := by norm_num
  have hb : ∀ᶠ t in 𝓝 s, |t| < T :=
    (continuous_abs.continuousAt.tendsto).eventually (gt_mem_nhds hs)
  let d (t : ℝ) (k : K) := ‖component q (exactSeq m w t k - exactSeq m w s k)‖^2
  have he (k : K) : Tendsto (fun t => d t k) (𝓝 s) (𝓝 0) := by
    have hh := ((exact_continuous m w k).tendsto s).sub_const (exactSeq m w s k)
    rw [sub_self] at hh
    have hz : Tendsto (fun t => ‖component q (exactSeq m w t k - exactSeq m w s k)‖)
        (𝓝 s) (𝓝 0) := by
      have hy := hh.norm
      rw [norm_zero] at hy
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy
        (fun _ => norm_nonneg _) (fun _ => component_bound _ _)
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using! hz.pow 2
  have hsum : Summable (fun k => raw w k ^ 2) := hw
  have hh := hsum.mul_left ((2*window 0 T)^2)
  have he' : Tendsto (fun t => ∑' k, d t k) (𝓝 s) (𝓝 0) := by
    rw [← tsum_zero (β := K) (α := ℝ)]
    refine tendsto_tsum_of_dominated_convergence hh he ?_
    filter_upwards [hb] with t ht k
    unfold d
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((component_bound _ _).trans ?_) 2
    exact ((norm_sub_le _ _).trans (add_le_add (target_bound hc ht.le m w k)
      (target_bound hc hs.le m w k))).trans_eq (by ring)
  have hsq : Tendsto (fun t => ‖solution hw m t q - solution hw m s q‖^2) (𝓝 s) (𝓝 0) :=
    he'.congr (fun t => (realize_difference (finite_limit hw m t) (finite_limit hw m s) q).tsum_eq)
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt

end SeedCore.V5.B8Energy

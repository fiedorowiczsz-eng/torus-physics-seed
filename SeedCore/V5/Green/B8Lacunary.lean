import SeedCore.V5.Green.B8StrongFields
import Mathlib.Analysis.PSeries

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
Sparse fixed data. The spinor can occupy an arbitrary injective
sequence of frequencies with amplitudes 1/(j+1). The electric
and magnetic components vanish.
-/

open B8Green (KernelSpace ThreeTorus torusMeasure)
open B8Multiplier (F parseval)
open MeasureTheory UnitAddTorus

local instance measure_B8Lacunary : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Lacunary : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


def size (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

theorem size_pos (j : ℕ) : 0 < size j := by unfold size; positivity

theorem size_sum : Summable (fun j => size j ^ 2) := by
  have hh := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ)^2)⁻¹) 1).mpr
    (Real.summable_nat_pow_inv.mpr (by decide))
  simpa only [size,inv_pow,Nat.cast_succ] using hh

def sparse (b : ℕ → K) (k : K) : Initial :=
  (((((Function.extend b size 0 k : ℝ) : ℂ),0),0),0)

theorem sparse_real (b : ℕ → K) : RealData (sparse b) ∧ Transverse (sparse b) := by
  constructor
  · intro k
    simp [sparse]
  · intro k
    simp [sparse,longitudinal]

theorem sparse_norm (b : ℕ → K) (k : K) : raw (sparse b) k = |Function.extend b size 0 k| := by
  simp [raw,sparse,observe,transport_apply,Prod.norm_def,Real.norm_eq_abs]

theorem sparse_energy {b : ℕ → K} (hb : Function.Injective b) : FiniteEnergy (sparse b) := by
  have he : (fun k => raw (sparse b) k ^2) =
      Function.extend b (fun j => size j ^2) 0 := by
    funext k
    rw [sparse_norm,sq_abs]
    by_cases h : k ∈ Set.range b
    · obtain ⟨j,rfl⟩ := h
      rw [hb.extend_apply,hb.extend_apply]
    rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]
    simp
  rw [FiniteEnergy,FinitePower,he]
  exact (summable_extend_zero hb).mpr size_sum

theorem sparse_not_absolute {b : ℕ → K} (hb : Function.Injective b) :
    ¬ FinitePower 1 (sparse b) := by
  intro h
  have he := (show Summable (fun k => raw (sparse b) k ^ 1) from h).comp_injective hb
  have hs : Summable size := by
    refine he.congr fun j => ?_
    rw [Function.comp_apply,pow_one,sparse_norm,hb.extend_apply,abs_of_pos (size_pos _)]
  have hn := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)⁻¹) 1).mp
    (by simpa only [Nat.cast_succ] using! hs)
  exact Real.not_summable_natCast_inv hn

theorem sparse_loss {b : ℕ → K} (hb : Function.Injective b) {j N : ℕ}
    (ho : b j ∉ band N) (s : State (uniformDims N)) (m : ℝ) :
    size j ≤ ‖interpolant N s .left₁ - solution (sparse_energy hb) m 0 .left₁‖ := by
  have h := realize_difference (finite_grid N s)
    (finite_limit (sparse_energy hb) m 0) Channel.left₁
  refine (sq_le_sq₀ (size_pos _).le (norm_nonneg _)).mp ?_
  have hd := le_hasSum h (b j) (fun _ _ => sq_nonneg _)
  simpa only [recover,ite_eq_right ho,zero_sub,exactSeq,exactAt,observe,exactState,
    flow_zero,component,Prod.fst_neg,sparse,hb.extend_apply,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (size_pos j)] using! hd

end SeedCore.V5.B8Energy

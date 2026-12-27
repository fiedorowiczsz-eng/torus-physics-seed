import SeedCore.V5.Green.B8Lacunary

/-!
For any proposed modulus there is one fixed finite-energy input
with no such order. The obstruction holds at every physical time,
even for the best in-band reconstruction, independently of the clock.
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

local instance measure_B8Slow : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Slow : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


theorem sparse_detect {b : ℕ → K} (hb : Function.Injective b) {j N : ℕ}
    (ho : b j ∉ band N) (s : State (uniformDims N)) (m t : ℝ) :
    ∃ q, size j / 2 ≤ ‖interpolant N s q - solution (sparse_energy hb) m t q‖ := by
  let v := exactSeq m (sparse b) t (b j)
  have he (q : Channel) : ‖component q v‖ ≤
      ‖interpolant N s q - solution (sparse_energy hb) m t q‖ := by
    have hh := realize_difference (finite_grid N s) (finite_limit (sparse_energy hb) m t) q
    have hu := le_hasSum hh (b j) (fun _ _ => sq_nonneg _)
    rw [component_sub,recover,ite_eq_right ho,component_zero,zero_sub,norm_neg] at hu
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hu
  have hn : diracDensity v.1 = size j ^ 2 := by
    change diracDensity (flow (dGen m (freq (b j))) t (sparse b (b j)).1) = _
    rw [dirac_norm]
    simp [diracDensity,normSq,sparse,hb.extend_apply,Real.norm_eq_abs]
  by_contra! h
  have hl (q : Channel) := (sq_lt_sq₀ (norm_nonneg _) (half_pos (size_pos j)).le).mpr
    ((he q).trans_lt (h q))
  have hs := hl .left₁
  have hu := hl .left₂
  have ht := hl .right₁
  have hv := hl .right₂
  simp only [component,diracDensity,normSq] at hn hs hu ht hv
  linarith

theorem subsequence (ρ : ℕ → ℝ) (hr : Tendsto ρ atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, |ρ (f j)| < size j ^ 2 := by
  have h (j : ℕ) : ∃ n : ℕ, ∀ N ≥ n, |ρ N| < size j ^ 2 := by
    apply eventually_atTop.1
    have H := hr.abs
    rw [abs_zero] at H
    exact H.eventually (gt_mem_nhds (pow_pos (size_pos j) _))
  choose d hd using h
  let f (j : ℕ) := ∑ i ∈ Finset.range (j+1), (d i + 1)
  refine ⟨f,strictMono_nat_of_lt_succ (fun j => ?_),fun j => hd j (f j) ?_⟩
  · unfold f
    rw [Finset.sum_range_succ (n := j+1)]
    omega
  · exact (Nat.le_succ (d j)).trans (Finset.single_le_sum (f := fun i => d i + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j)))

def escape (f : ℕ → ℕ) (j : ℕ) : K := fun _ => (f j:ℤ)+1

theorem escape_injective {f : ℕ → ℕ} (hf : StrictMono f) : Function.Injective (escape f) := by
  intro i j he
  apply hf.injective
  have hh := congrFun he 0
  unfold escape at hh
  omega

theorem escape_omitted (f : ℕ → ℕ) (j : ℕ) : escape f j ∉ band (f j) := by
  intro h
  have he := (B8Green.mem_box _ _).mp h 0
  unfold escape at he
  omega

theorem no_rate (ρ : ℕ → ℝ) (hr : Tendsto ρ atTop (𝓝 0)) :
    ∃ w : Data3, ∃ hw : FiniteEnergy w, RealData w ∧ Transverse w ∧ ¬ FinitePower 1 w ∧
      ∀ C : ℝ, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∀ (s : State (uniformDims N)) (m t : ℝ),
        ∃ q, C * |ρ N| < ‖interpolant N s q - solution hw m t q‖ := by
  obtain ⟨f,hf,hs⟩ := subsequence ρ hr
  have hi := escape_injective hf
  obtain ⟨ha,ht⟩ := sparse_real (escape f)
  refine ⟨sparse (escape f),sparse_energy hi,ha,ht,sparse_not_absolute hi,?_⟩
  intro C N₀
  obtain ⟨j,hj,hj'⟩ := ((hf.tendsto_atTop.eventually (eventually_ge_atTop N₀)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * |C|)))).exists
  have he : |C| * size j < 1 / 2 := by
    rw [size,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hb : C * |ρ (f j)| < size j / 2 := by
    refine (mul_le_mul (le_abs_self C) (hs j).le (abs_nonneg _) (abs_nonneg _)).trans_lt ?_
    exact (show |C| * size j ^2 = (|C| * size j) * size j by ring).trans_lt
      ((mul_lt_mul_of_pos_right he (size_pos j)).trans_eq (by ring))
  refine ⟨f j,hj,fun s m t => ?_⟩
  obtain ⟨q,hq⟩ := sparse_detect hi (escape_omitted f j) s m t
  exact ⟨q,hb.trans_le hq⟩

end SeedCore.V5.B8Energy

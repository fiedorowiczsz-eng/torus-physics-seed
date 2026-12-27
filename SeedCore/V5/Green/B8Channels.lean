import SeedCore.V5.Green.B8Dominated
import SeedCore.V5.Green.B8Mult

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
All thirteen physical components. The sign of the physical curl is
fixed by the phase exp(+i k·x) of the frozen Fourier synthesis.
-/

open B8Green (KernelSpace ThreeTorus torusMeasure)
open B8Multiplier (F parseval)
open MeasureTheory UnitAddTorus

local instance measure_B8Channels : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance probability_B8Channels : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


inductive Channel
  | left₁ | left₂ | right₁ | right₂
  | potential (a : Fin 3)
  | electric (a : Fin 3)
  | magnetic (a : Fin 3)
  deriving DecidableEq, Fintype

theorem channel_count : Fintype.card Channel = 13 := by decide

def component (q : Channel) (v : Observed) : ℂ :=
  match q with
  | .left₁ => v.1.1.1
  | .left₂ => v.1.1.2
  | .right₁ => v.1.2.1
  | .right₂ => v.1.2.2
  | .potential a => v.2.1 a
  | .electric a => v.2.2.1 a
  | .magnetic a => Complex.I * v.2.2.2 a

theorem component_zero (q : Channel) : component q 0 = 0 := by cases q <;> simp [component]

theorem component_sub (q : Channel) (u v : Observed) :
    component q (u-v) = component q u - component q v := by
  cases q <;> simp [component,mul_sub]

theorem component_bound (q : Channel) (v : Observed) : ‖component q v‖ ≤ ‖v‖ := by
  cases q with
  | left₁ => exact (norm_fst_le v.1.1).trans ((norm_fst_le v.1).trans (norm_fst_le v))
  | left₂ => exact (norm_snd_le v.1.1).trans ((norm_fst_le v.1).trans (norm_fst_le v))
  | right₁ => exact (norm_fst_le v.1.2).trans ((norm_snd_le v.1).trans (norm_fst_le v))
  | right₂ => exact (norm_snd_le v.1.2).trans ((norm_snd_le v.1).trans (norm_fst_le v))
  | potential a => exact (norm_le_pi_norm _ a).trans ((norm_fst_le v.2).trans (norm_snd_le v))
  | electric a => exact (norm_le_pi_norm _ a).trans ((norm_fst_le v.2.2).trans
      ((norm_snd_le v.2).trans (norm_snd_le v)))
  | magnetic a =>
    rw [component,norm_mul,Complex.norm_I,one_mul]
    exact (norm_le_pi_norm _ a).trans ((norm_snd_le v.2.2).trans
      ((norm_snd_le v.2).trans (norm_snd_le v)))

theorem component_le {v : Observed} {b : ℝ} (hb : 0 ≤ b) (h : ∀ q, ‖component q v‖ ≤ b) :
    ‖v‖ ≤ b := by
  have ha (a : Fin 3) : ‖v.2.2.2 a‖ ≤ b := by
    simpa [component] using h (.magnetic a)
  simp only [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hb]
  exact ⟨⟨⟨h .left₁,h .left₂⟩,⟨h .right₁,h .right₂⟩⟩,fun a => h (.potential a),
    fun a => h (.electric a),ha⟩

def Energy (v : K → Observed) := Summable (fun k => ‖v k‖ ^ 2)

theorem energy_of_bound {v : K → Observed} {b : K → ℝ}
    (hb : Summable (fun k => b k ^ 2)) (h : ∀ k, ‖v k‖ ≤ b k) : Energy v :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k =>
    pow_le_pow_left₀ (norm_nonneg _) (h k) 2) hb

theorem energy_iff (v : K → Observed) :
    Energy v ↔ ∀ q, Summable (fun k => ‖component q (v k)‖ ^ 2) := by
  constructor
  · intro h q
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => pow_le_pow_left₀ (norm_nonneg _) (component_bound q (v k)) 2) h
  intro h
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (summable_sum (s := Finset.univ) fun q _ => h q)
  intro k
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
  exact component_le (Real.sqrt_nonneg _) fun q => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun a => ‖component a (v k)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ q))

def realize {v : K → Observed} (hv : Energy v) (q : Channel) : KernelSpace :=
  F.symm ⟨fun k => component q (v k),by
    apply memℓp_gen
    simpa using (energy_iff v).mp hv q⟩

theorem realize_coeff {v : K → Observed} (hv : Energy v) (q : Channel) (k : K) :
    F (realize hv q) k = component q (v k) := by
  rw [realize,LinearIsometryEquiv.apply_symm_apply]

theorem realize_difference {u v : K → Observed} (hu : Energy u) (hv : Energy v)
    (q : Channel) :
    HasSum (fun k => ‖component q (u k - v k)‖ ^ 2)
      (‖realize hu q - realize hv q‖^2) := by
  simpa only [map_sub,lp.coeFn_sub,Pi.sub_apply,realize_coeff,component_sub]
    using parseval (realize hu q - realize hv q)

end SeedCore.V5.B8Energy

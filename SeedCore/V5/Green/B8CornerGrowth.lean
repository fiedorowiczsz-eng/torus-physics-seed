import SeedCore.V5.Green.B8CornerGain
import SeedCore.V5.Green.B8CornerEnergy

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

namespace EdgeCFL
open scoped Real

theorem at_tick (m r : ℝ) (N : ℕ) (w : Data3) {δ : ℝ} (hd : 0 < δ)
    (n : ℕ) (q : Channel) :
    viewed m r N w δ (n*δ) q = interpolant N (scheme m r N w δ n) q := by
  have hn : 0 ≤ (n:ℝ)*δ := by positivity
  have he : |(n:ℝ)*δ| / δ = n := by rw [abs_of_nonneg hn,mul_div_cancel_right₀ _ hd.ne']
  simp only [viewed,blend,signedStep,not_lt.mpr hn,fraction,ticks,he,ite_false]
  simp

namespace Choice
variable {t : ℕ → ℝ} (b : Choice t)

def time (j : ℕ) := (count j:ℝ)*t (b.grid j)

theorem time_positive (j : ℕ) : 0 < b.time j :=
  mul_pos (by unfold count; positivity) (b.sample j).positive

theorem time_small : Tendsto b.time atTop (𝓝 0) := by
  have hl : Tendsto size atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun j => (b.time_positive j).le) (fun j => (b.sample j).short.le) hl

/-- Single Fourier coefficient, recovered from the real grid after exactly
(j+1)^2 actual time steps, compared to the full continuum solution. -/
theorem error_lower (m r : ℝ) (j : ℕ) :
    3*((j:ℝ)+1)/8 - 2*factor 0 ≤
      ‖viewed m r (b.grid j) b.datum (t (b.grid j)) (b.time j) (.electric 0) -
        solution b.finite m (b.time j) (.electric 0)‖ := by
  let k := b.key j
  let s := scheme m r (b.grid j) b.datum (t (b.grid j)) (count j)
  let u := recover (b.grid j) s k
  let v := exactSeq m b.datum (b.time j) k
  let q := Channel.electric 0
  have high : 3*((j:ℝ)+1)/8 ≤ ‖component q u‖ := by
    have hk : k ∈ band (b.grid j) := included (b.grid j)
    unfold u s
    rw [recovery b.real,approx,ite_eq_left hk,show b.datum k = _ from b.present j]
    exact (b.sample j).gain _ _
  have low : ‖component q v‖ ≤ 2*factor 0 := by
    refine (norm_le_pi_norm v.2.2.1 0).trans ((norm_fst_le v.2.2).trans ?_)
    refine (em_exact (c := 0) (by norm_num) m k (b.datum k) (b.time j)).trans ?_
    have hf : 0 ≤ factor 0 := le_trans (by norm_num) (factor_two _)
    rw [mass,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((b.raw_bound j k (.inl rfl)).trans
      (by linarith [size_one j])) hf
  have h := realize_difference (finite_grid (b.grid j) s)
    (finite_limit b.finite m (b.time j)) q
  have hd := le_hasSum h k (fun _ _ => sq_nonneg _)
  rw [component_sub] at hd
  refine (sub_le_sub high low).trans ((norm_sub_norm_le _ _).trans ?_)
  unfold time
  rw [at_tick m r _ _ (b.sample j).positive]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hd
end Choice

end EdgeCFL
end SeedCore.V5.B8Energy

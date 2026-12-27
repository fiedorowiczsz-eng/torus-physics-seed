import SeedCore.V5.Green.B8CriticalClock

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

def corner (N : ℕ) : K := fun _ => ((N/2:ℕ):ℤ)
def peak (N : ℕ) : ℝ := 2 * π * ((N/2:ℕ):ℝ)
def phaseHalf (N : ℕ) := meshH N * peak N / 2
def attenuation (N : ℕ) := Real.sinc (phaseHalf N)
def symbol (N : ℕ) := peak N * attenuation N
def zeta (N : ℕ) (t : ℝ) := 3 * (t * symbol N)^2

theorem included (N : ℕ) : corner N ∈ band N := by
  apply (B8Green.mem_box _ _).mpr
  intro i
  change ((↑(N/2:ℕ) : ℤ).natAbs) ≤ N/2
  rw [Int.natAbs_natCast]

theorem peak_lower {N : ℕ} (hN : 2 ≤ N) : 1 ≤ peak N := by
  have hn : (1:ℝ) ≤ ((N/2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N/2 by omega)
  nlinarith [Real.pi_gt_three,show peak N = 2*π*((N/2:ℕ):ℝ) from rfl]

theorem angle_limit : Tendsto phaseHalf atTop (𝓝 (π/2)) := by
  have hh : Tendsto (fun N => π/2 - π * meshH N) atTop (𝓝 (π/2)) := by
    simpa using tendsto_const_nhds.sub (hlim.const_mul π)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
  · intro N
    have hu : (N:ℝ) + 1 ≤ 2*((N/2:ℕ):ℝ) + 2 := by
      exact_mod_cast (show N+1 ≤ 2*(N/2) + 2 by omega)
    unfold phaseHalf peak meshH
    field_simp
    linarith
  · intro N
    have hu : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    unfold phaseHalf peak meshH
    field_simp
    linarith

theorem attenuation_limit : Tendsto attenuation atTop (𝓝 (2/π)) := by
  have he := (Real.continuous_sinc.tendsto _).comp angle_limit
  rw [Real.sinc_of_ne_zero (show π/2 ≠ 0 by positivity), Real.sin_pi_div_two,
    one_div_div] at he
  exact he

theorem phase_symbol (N : ℕ) : meshH N * symbol N = 2 * Real.sin (phaseHalf N) := by
  unfold symbol attenuation
  rw [← mul_assoc,show meshH N * peak N = 2 * phaseHalf N by unfold phaseHalf; ring,
    mul_assoc]
  by_cases hz : phaseHalf N = 0
  · simp [hz]
  rw [Real.sinc_of_ne_zero hz,mul_div_cancel₀ _ hz]

theorem corner_limit (d : ℝ) :
    Tendsto (fun N => zeta N (d * meshH N)) atTop (𝓝 (12*d^2)) := by
  have hs : Tendsto (fun N => Real.sin (phaseHalf N)) atTop (𝓝 (Real.sin (π/2))) :=
    (Real.continuous_sin.tendsto _).comp angle_limit
  have he := ((hs.const_mul 2).const_mul d).pow 2
  have ht := he.const_mul 3
  rw [Real.sin_pi_div_two,show 3 * (d*(2*1))^2 = 12*d^2 by ring] at ht
  exact ht.congr (fun N => by rw [zeta,mul_assoc d,phase_symbol])

def Margin (t : ℕ → ℝ) := ∃ c : ℝ, ∀ᶠ N in atTop, CFL c N (t N)

theorem close_or_above {t : ℕ → ℝ} (ht : ¬ Margin t) {c : ℝ} (hc : 3 < c) (hu : c < 4) :
    ∃ᶠ N in atTop, c < zeta N (t N) := by
  let d := Real.sqrt ((c+4)/24)
  have he : d^2 = (c+4)/24 := Real.sq_sqrt (by linarith)
  have hp : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have ha : c < 12*d^2 := by linarith
  intro h
  apply ht
  refine ⟨d,?_⟩
  filter_upwards [h,(corner_limit d).eventually (lt_mem_nhds ha)] with N hN hδ
  refine ⟨hp,by linarith,?_⟩
  by_contra! hbad
  apply hN
  refine lt_of_lt_of_le hδ ?_
  unfold zeta
  rw [mul_pow,mul_pow (t N)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hp (hpos N))]; exact hbad.le))
    (sq_nonneg _)) (by norm_num)

end EdgeCFL
end SeedCore.V5.B8Energy

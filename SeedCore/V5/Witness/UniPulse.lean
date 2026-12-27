import SeedCore.V5.Unification.UniData
import Mathlib.Analysis.Calculus.LHopital
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open Filter Topology

/-- Two-sided, quantitative version of immediate flux generation.
No Taylor expansion of a lattice solution is postulated. -/
theorem quadratic_limit {B dB : ℝ → ℝ} {a : ℝ} (h : ∀ t, HasDerivAt B (dB t) t)
    (h₀ : B 0 = 0) (h₁ : dB 0 = 0) (h₂ : HasDerivAt dB (2*a) 0) :
    Tendsto (fun t => B t / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
  have hh : Tendsto (fun t => t⁻¹ * dB t) (𝓝[≠] (0 : ℝ)) (𝓝 (2*a)) := by
    simpa only [zero_add,h₁,sub_zero,smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp h₂
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := dB) (g' := fun t => 2*t)
    (Eventually.of_forall h) (Eventually.of_forall hd) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (show t ≠ 0 from ht)
  · simpa only [h₀] using (h 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · simpa using (hd 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · have he := hh.div_const 2
    rw [show 2 * a / 2 = a by ring] at he
    exact he.congr fun t => by simp only [div_eq_mul_inv,mul_inv]; ring

/-- Strict excitation on a punctured interval, with the sign fixed by q. -/
theorem quadratic_punctured {B : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (ht : Tendsto (fun t => B t / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 a)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < a * B t ∧ B t ≠ 0 := by
  have hp := (ht.const_mul a).eventually (lt_mem_nhds (mul_self_pos.mpr ha))
  filter_upwards [hp,self_mem_nhdsWithin] with t ht' hne
  have he : 0 < a * B t := by
    change 0 < a * (B t / t ^ 2) at ht'
    rw [← mul_div_assoc] at ht'
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero (show t ≠ 0 from hne))).mp ht'
  exact ⟨he,fun hb => by rw [hb,mul_zero] at he; exact lt_irrefl _ he⟩

theorem quadratic_immediate {B : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (ht : Tendsto (fun t => B t / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 a))
    (ε : ℝ) (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ B t ≠ 0 := by
  have hh := (quadratic_punctured ha ht).filter_mono (nhdsGT_le_nhdsNE (a := 0))
  have hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < ε :=
    (gt_mem_nhds hε).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨⟨_,hne⟩,hlt⟩,ht₀⟩ := ((hh.and hl).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  exact ⟨t,ht₀,hlt,hne⟩

end SeedCore.V5.Product

import SeedCore.V5.Green.B8CornerLimit
import SeedCore.V5.Green.B8Lacunary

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

def count (j : ℕ) := (j+1)^2

structure Sample (j N : ℕ) (t : ℝ) : Prop where
  large : 2 ≤ N
  positive : 0 < t
  accurate : 1/2 < attenuation N
  late : 3 < zeta N t
  short : (count j:ℝ) * t < size j
  resonant : (count j:ℝ)/2 ≤ response (zeta N t) (count j)

theorem sampling {t : ℕ → ℝ} (ht : ¬ Margin t) (ht₀ : Tendsto t atTop (𝓝 0))
    (htp : ∀ᶠ N in atTop, 0 < t N) (j M : ℕ) : ∃ N ≥ M, Sample j N (t N) := by
  obtain ⟨c,hc,hu,h⟩ := neighborhood (count j) (by unfold count; positivity)
  have he : (1:ℝ)/2 < 2/π := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hm := attenuation_limit.eventually (lt_mem_nhds he)
  have hs : ∀ᶠ N in atTop, (count j:ℝ) * t N < size j := by
    have hc := ht₀.const_mul (count j:ℝ)
    rw [mul_zero] at hc
    exact hc.eventually (gt_mem_nhds (size_pos j))
  have hg := eventually_ge_atTop (max M 2)
  obtain ⟨N,hN,ha,hb,hp,hh⟩ := ((close_or_above ht hc hu).and_eventually
    (hg.and (hm.and (htp.and hs)))).exists
  exact ⟨N,(le_max_left _ _).trans ha,⟨(le_max_right _ _).trans ha,hp,hb,hc.trans hN,hh,
    h _ hN.le⟩⟩

theorem sparse_samples {t : ℕ → ℝ} (ht : ¬ Margin t) (ht₀ : Tendsto t atTop (𝓝 0))
    (htp : ∀ᶠ N in atTop, 0 < t N) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ StrictMono (fun j => b j / 2) ∧ ∀ j, Sample j (b j) (t (b j)) := by
  choose go hgo using sampling ht ht₀ htp
  let b := Nat.rec (motive := fun _ => ℕ) (go 0 0) (fun j y => go (j+1) (y+2))
  have step (j : ℕ) : b j + 2 ≤ b (j+1) := (hgo (j+1) (b j+2)).1
  refine ⟨b,strictMono_nat_of_lt_succ (fun j => by have := step j; omega),
    strictMono_nat_of_lt_succ ?_,?_⟩
  · intro j
    have := step j
    change b j/2 < b (j+1)/2
    omega
  · rintro (_|j)
    · exact (hgo 0 0).2
    · exact (hgo (j+1) (b j+2)).2

theorem count_size (j : ℕ) : (count j:ℝ)*size j = (j:ℝ)+1 := by
  unfold count size
  push_cast
  field_simp

end EdgeCFL
end SeedCore.V5.B8Energy

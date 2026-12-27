import SeedCore.V5.Sector.OnsetJet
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

end SeedCore.V5.Product

namespace SeedCore.V5.Onset

open SeedCore.V5.Product
open Filter Topology

variable {f : ℝ → ℝ} {a : ℝ} {k n : ℕ}

theorem Jet.lower (h : Jet f n a) (hlt : k < n) : Jet f k 0 := by
  have ha := (show ContinuousAt (fun t : ℝ => t^(n-k)) 0 from by fun_prop).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  unfold Jet at *
  have hl := h.mul ha
  rw [zero_pow (Nat.sub_pos_of_lt hlt).ne',mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [pow_sub₀ _ ht hlt.le]
  field_simp

variable {g : ℕ → ℝ → ℝ}

/-- The values at 0 of a differential tower can be recovered from
the leading power with no analyticity assumption. -/
theorem leading_tower (hd : ∀ i t, HasDerivAt (g i) (g (i+1) t) t)
    (h : ∀ i < n, g i 0 = 0) : Jet (g 0) n (g n 0 / n.factorial) := by
  induction n generalizing g with
  | zero =>
    simpa using Jet.of_continuous (hd 0 0).continuousAt
  | succ n ih =>
    have hh := ih (g := fun j => g (j+1)) (fun i => hd (i+1))
      (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    have hj := hh.integrate (hd 0) (h 0 (Nat.zero_lt_succ _))
    rw [Nat.factorial_succ,Nat.cast_mul]
    convert hj using 1
    ring

theorem tower_at_zero (hd : ∀ i t, HasDerivAt (g i) (g (i+1) t) t)
    (h : Jet (g 0) n a) :
    (∀ i < n, g i 0 = 0) ∧ g n 0 = a * n.factorial := by
  have hz : ∀ i < n, g i 0 = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hh := leading_tower (n := i) hd (fun k hk => ih k hk (hk.trans hi))
      have he := tendsto_nhds_unique hh (h.lower hi)
      exact (div_eq_zero_iff.mp he).resolve_right (by positivity)
  have he := tendsto_nhds_unique (leading_tower hd hz) h
  exact ⟨hz,(div_eq_iff (by positivity : (n.factorial : ℝ) ≠ 0)).mp he⟩

end SeedCore.V5.Onset

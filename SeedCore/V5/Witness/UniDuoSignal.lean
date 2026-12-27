import SeedCore.V5.Witness.UniDuo
import SeedCore.V5.Witness.UniOutside
import SeedCore.V5.Witness.UniPulse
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

namespace SeedCore.V5.LightU

open SeedCore.V5.Product

open Filter Topology

theorem any_flux (q F : ℝ) :
    ∃ z : Path, (∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode), Unified l hl b q (bias F) z) ∧
      ExactFlux q F z := by
  obtain ⟨z,hw,hf⟩ := prescribed q F
  exact ⟨z,fun l hl b => (hw l hl b).unify,hf⟩

theorem spontaneous (q : ℝ) (hq : q ≠ 0) :
    ∃ z : Path, (∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode), Unified l hl b q 0 z) ∧
      PairN.Excitation pole q (P z) (D z) (A z) (E z) ∧ ExactFlux q 0 z ∧
      Tendsto (fun t => B z t / t^2) (𝓝[≠] (0 : ℝ)) (𝓝 (-q)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (-q) * B z t ∧ B z t ≠ 0 := by
  obtain ⟨z,hw,hx,hf⟩ := excited q hq
  have ht := quadratic_limit (a := -q) hf.rate hf.start hf.speed
    (hf.acceleration.congr_deriv (by ring))
  exact ⟨z,fun l hl b => (hw l hl b).unify,hx,hf,ht,quadratic_punctured (neg_ne_zero.mpr hq) ht⟩

theorem outside_at {q M : ℝ} {a : LinkArray twoSites} (h : PairN.Huge q M a) :
    Outside q a := above_full_turn (i := 2) (j := 0) (x := 0)
      ((le_max_right M (2 * Real.pi)).trans_lt h.1)

theorem unlimited (q M : ℝ) (hq : q ≠ 0) :
    ∃ z : Path, (∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode),
      Unified l hl b q (bias (largeFlux q M)) z) ∧ ExactFlux q (largeFlux q M) z ∧
      PairN.Huge q M (A z 0) ∧ Outside q (A z 0) ∧ J q z 0 ≠ 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
        PairN.Huge q M (A z t) ∧ Outside q (A z t) ∧ V z t < 0 ∧ B z t < B z 0 := by
  obtain ⟨z,hw,hf,hu,hj,δ,hδ,hi⟩ := huge q M hq
  refine ⟨z,fun l hl b => (hw l hl b).unify,hf,hu,outside_at hu,hj,δ,hδ,?_⟩
  intro t ht htδ
  obtain ⟨h,h'⟩ := hi t ht htδ
  exact ⟨h,outside_at h,h'⟩

end SeedCore.V5.LightU

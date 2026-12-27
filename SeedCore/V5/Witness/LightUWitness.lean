import SeedCore.V5.Witness.LightUFlux
import SeedCore.V5.Witness.LightUEnergy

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
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5.B1YM hiding flux
open SeedCore.V5.Product
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.LightU

/-!
Two global witnesses and the stronger, freely prescribed initial flux.
The same initial data solve both Yukawa conventions at zero coupling.
-/

open scoped Topology

structure ExactFlux (q F : ℝ) (z : Path) : Prop where
  start : B z 0 = F
  speed : V z 0 = 0
  curl : flux (J q z 0) 2 0 0 = -2 * q
  rate : ∀ t, HasDerivAt (B z) (V z t) t
  second : ∀ t, HasDerivAt (V z) (drive q z t) t
  acceleration : HasDerivAt (V z) (-4 * F - 2 * q) 0
  departure : ∀ c : ℝ, c * (-4 * F - 2 * q) < 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → c * V z t < 0 ∧ c * (B z t - F) < 0

/-- A single solution of the full system on ℝ for *any prescribed*
initial real flux F, with no bound on qF and no assumption on alignment. -/
theorem prescribed (q F : ℝ) :
    ∃ z : Path, (∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode), Witness l hl b q (bias F) z) ∧
      ExactFlux q F z := by
  obtain ⟨s, ⟨hs,h⟩, _⟩ := orbit_global q (initial (bias F))
  exact ⟨path s, h.witness hs, start_flux hs, start_speed hs, start_current q hs, h.rate,
    h.acceleration, (h.acceleration 0).congr_deriv (start_drive q hs), fun _ => h.departure hs⟩

variable {q F : ℝ} {z : Path}

theorem ExactFlux.current_ne (h : ExactFlux q F z) (hq : q ≠ 0) : J q z 0 ≠ 0 := by
  intro he
  have hc := h.curl
  rw [he, flux_zero] at hc
  exact (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hq) hc.symm

theorem ExactFlux.early (h : ExactFlux q 0 z) (hq : q ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → q * V z t < 0 ∧ q * B z t < 0 := by
  have hn : q * (-4 * 0 - 2 * q) < 0 := by nlinarith [sq_pos_of_ne_zero hq]
  simpa only [sub_zero] using h.departure q hn

theorem ExactFlux.excitation (h : ExactFlux q 0 z) (hq : q ≠ 0)
    (ha : A z 0 = 0) :
    PairN.Excitation pole q (P z) (D z) (A z) (E z) := by
  refine ⟨?_, h.curl, h.current_ne hq, h.rate, ?_, ?_⟩
  · rw [ha]
    funext a b x
    exact flux_zero a b x
  · have hh := h.acceleration
    rw [show -4 * 0 - 2 * q = -2 * q by ring] at hh
    exact hh
  · intro ε hε
    obtain ⟨δ,hδ,hd⟩ := h.early hq
    obtain ⟨t,ht,hu⟩ := exists_between (lt_min hδ hε)
    obtain ⟨htδ,htε⟩ := lt_min_iff.mp hu
    refine ⟨t, ht, htε, ?_⟩
    change B z t ≠ 0
    intro he
    have hh := (hd t ht htδ).2
    rw [he, mul_zero] at hh
    exact lt_irrefl _ hh

/-- Excitation from zero potential and zero electric field. The sign of
qB is strictly negative throughout a right interval. -/
theorem excited (q : ℝ) (hq : q ≠ 0) :
    ∃ z : Path, (∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode), Witness l hl b q 0 z) ∧
      PairN.Excitation pole q (P z) (D z) (A z) (E z) ∧ ExactFlux q 0 z := by
  obtain ⟨z,hw,h⟩ := prescribed q 0
  rw [bias_zero] at hw
  have ha := (hw 0 le_rfl .chiral).solution.initA.trans sheet_zero
  exact ⟨z,hw,h.excitation hq ha,h⟩

/-- This threshold works uniformly even for small nonzero |q|. -/
def largeFlux (q M : ℝ) : ℝ :=
  let H := max M (2 * Real.pi) + 1
  H + H / |q| + |q|

theorem large_bounds (q M : ℝ) (hq : q ≠ 0) :
    max M (2 * Real.pi) < |q * largeFlux q M| ∧
    max M (2 * Real.pi) < |largeFlux q M| ∧ -4 * largeFlux q M - 2 * q < 0 := by
  let H := max M (2 * Real.pi) + 1
  have hp : 0 < H := by unfold H; positivity
  have hq' := abs_pos.mpr hq
  have hd := div_pos hp hq'
  have hu : H / |q| < largeFlux q M := by
    change H / |q| < H + H / |q| + |q|
    linarith
  have hl : H + |q| < largeFlux q M := by
    change H + |q| < H + H / |q| + |q|
    linarith
  have he : 0 < largeFlux q M := hd.trans hu
  rw [abs_mul, abs_of_pos he]
  have hv := (div_lt_iff₀ hq').mp hu
  rw [mul_comm] at hv
  have hH : max M (2 * Real.pi) < H := lt_add_one _
  exact ⟨hH.trans hv, hH.trans (by linarith), by linarith [neg_le_abs q]⟩

theorem ExactFlux.huge_interval (h : ExactFlux q F z) {M : ℝ}
    (hu : PairN.Huge q M (A z 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → PairN.Huge q M (A z t) := by
  have hb := (h.rate 0).continuousAt
  have hq : ContinuousAt (fun t => |q * B z t|) 0 := (continuousAt_const.mul hb).abs
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), PairN.Huge q M (A z t) :=
    (hq.eventually (lt_mem_nhds hu.1)).and (hb.abs.eventually (lt_mem_nhds hu.2))
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hs
  exact ⟨δ,hδ,fun t ht => he (by rwa [Real.dist_eq, sub_zero])⟩

/-- The huge-flux witness moves, keeps the same nonzero initial current,
and remains above both bounds on an open interval about zero. -/
theorem huge (q M : ℝ) (hq : q ≠ 0) :
    ∃ z : Path, (∀ (l : ℝ) (hl : 0 ≤ l) (b : Mode),
      Witness l hl b q (bias (largeFlux q M)) z) ∧
      ExactFlux q (largeFlux q M) z ∧ PairN.Huge q M (A z 0) ∧ J q z 0 ≠ 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
        PairN.Huge q M (A z t) ∧ V z t < 0 ∧ B z t < B z 0 := by
  obtain ⟨z,hw,h⟩ := prescribed q (largeFlux q M)
  obtain ⟨h₁,h₂,h₃⟩ := large_bounds q M hq
  have hu : PairN.Huge q M (A z 0) := by
    change max M (2 * Real.pi) < |q * B z 0| ∧ max M (2 * Real.pi) < |B z 0|
    rw [h.start]
    exact ⟨h₁,h₂⟩
  obtain ⟨δ,hδ,hi⟩ := h.huge_interval hu
  obtain ⟨ε,hε,he⟩ := h.departure 1 (by rwa [one_mul])
  refine ⟨z,hw,h,hu,h.current_ne hq,min δ ε,lt_min hδ hε,?_⟩
  intro t ht htδε
  obtain ⟨htδ,htε⟩ := lt_min_iff.mp htδε
  refine ⟨hi t (by rwa [abs_of_pos ht]), ?_⟩
  rw [h.start]
  simpa only [one_mul, sub_neg] using he t ht htε

end SeedCore.V5.LightU

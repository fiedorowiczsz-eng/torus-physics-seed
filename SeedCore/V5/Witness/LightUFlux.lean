import SeedCore.V5.Witness.LightUSolution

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
With the oriented plaquette (2,0) at the origin the field satisfies
B'' = −4 B − 2 q cos(q A₂(0)). A bias on the unoccupied layer lets
us prescribe any B(0) while keeping exactly the same nonzero initial J.
-/

open scoped Topology

def drive (q : ℝ) (z : Path) (t : ℝ) : ℝ :=
  -4 * B z t - 2 * q * Real.cos (q * A z t 2 0)

def J (q : ℝ) (z : Path) (t : ℝ) :=
  jrChargeCurrent pole 0 q (embed pole q (A z t)) (PairN.paired pole (P z) (D z) t)

/-- The initial link is zero on matter and −F on the empty layer. -/
def bias (F : ℝ) : Plane := fun x => pulse F x - F

theorem bias_origin (F : ℝ) : bias F 0 = 0 := by simp [bias, pulse, occupied]

theorem bias_zero : bias 0 = 0 := by funext x; simp [bias, pulse_zero]

theorem bias_flux (F : ℝ) : flux (sheet (bias F)) 2 0 0 = F := by
  rw [sheet_flux, bias_origin]
  simp [bias, pulse, occupied, shifted_ne]

variable {q F : ℝ} {s : ℝ → Reduced}

theorem Orbit.rate (h : Orbit q s) (t : ℝ) :
    HasDerivAt (B (path s)) (V (path s) t) t := by
  change HasDerivAt (fun u => flux (sheet (s u).2.1) 2 0 0)
    (-flux (sheet (s t).2.2) 2 0 0) t
  have hh (x : Site) : HasDerivAt (fun u => (s u).2.1 x) (-(s t).2.2 x) t :=
    h.potential_rate t 2 x
  simp only [sheet_flux]
  refine ((hh 0).sub (hh (after 0 0))).congr_deriv ?_
  ring

theorem Orbit.acceleration (h : Orbit q s) (t : ℝ) :
    HasDerivAt (V (path s)) (drive q (path s) t) t := by
  change HasDerivAt (fun u => -flux (sheet (s u).2.2) 2 0 0) _ t
  have hc := h.electric_rate t 2
  simp only [electric, potential, sheet_magnetic] at hc
  simp only [sheet, ite_true] at hc
  simp only [sheet_flux]
  refine ((hc 0).sub (hc (after 0 0))).neg.congr_deriv ?_
  simp only [drive, B, A, path, lift, potential, sheet_flux]
  simp [source, occupied, shifted_ne, twoSites_twice, sheet]
  ring

theorem Orbit.continuous_drive (h : Orbit q s) (t : ℝ) :
    ContinuousAt (drive q (path s)) t := by
  have ha : ContinuousAt (fun u => A (path s) u 2 0) t :=
    (h.potential_rate t 2 0).continuousAt
  have hqa : ContinuousAt (fun u => q * A (path s) u 2 0) t := continuousAt_const.mul ha
  have hcos : ContinuousAt (fun u => Real.cos (q * A (path s) u 2 0)) t :=
    Real.continuous_cos.continuousAt.comp hqa
  exact (continuousAt_const.mul (h.rate t).continuousAt).sub (continuousAt_const.mul hcos)

theorem start_flux (hs : s 0 = initial (bias F)) : B (path s) 0 = F := by
  change flux (potential (s 0)) 2 0 0 = F
  rw [hs]
  exact bias_flux F

theorem start_current (q : ℝ) (hs : s 0 = initial (bias F)) :
    flux (J q (path s) 0) 2 0 0 = -2 * q := by
  change flux (jrChargeCurrent pole 0 q (embed pole q (potential (s 0)))
    (join pole (readP (lift (s 0))) (readD (lift (s 0))))) 2 0 0 = _
  rw [jr_source, sheet_flux, hs]
  simp [initial, source, occupied, bias_origin, shifted_ne]

theorem start_speed (hs : s 0 = initial (bias F)) : V (path s) 0 = 0 := by
  change -flux (electric (s 0)) 2 0 0 = 0
  rw [hs]
  simp [initial, electric, sheet_zero, flux_zero]

theorem start_drive (q : ℝ) (hs : s 0 = initial (bias F)) :
    drive q (path s) 0 = -4 * F - 2 * q := by
  rw [drive, start_flux hs]
  change -4 * F - 2 * q * Real.cos (q * (s 0).2.1 0) = _
  rw [hs]
  simp [initial, bias_origin]

/-- Sign preservation by integration, using the mean value theorem.
The weight may have either sign. -/
theorem signed_step {f g : ℝ → ℝ} {c δ : ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 = 0)
    (hg : ∀ t, 0 < t → t < δ → c * g t < 0) :
    ∀ t, 0 < t → t < δ → c * f t < 0 := by
  intro t ht htδ
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (h u).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g ht hc.continuousOn (fun u _ => h u)
  rw [h0, sub_zero, sub_zero] at he
  rw [← (eq_div_iff ht.ne').mp he, ← mul_assoc]
  exact mul_neg_of_neg_of_pos (hg u hu.1 (hu.2.trans htδ)) ht

/-- Nonzero acceleration implies a strict displacement on a whole right
neighbourhood. For F = 0 use c = q. For large positive F use c = 1. -/
theorem Orbit.departure (h : Orbit q s) (hs : s 0 = initial (bias F))
    {c : ℝ} (hc : c * (-4 * F - 2 * q) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ →
      c * V (path s) t < 0 ∧ c * (B (path s) t - F) < 0 := by
  have hd : ContinuousAt (fun t => c * drive q (path s) t) 0 :=
    continuousAt_const.mul (h.continuous_drive 0)
  rw [← start_drive q hs] at hc
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), c * drive q (path s) t < 0 :=
    hd.eventually (gt_mem_nhds hc)
  obtain ⟨δ,hδ,hpδ⟩ := Metric.eventually_nhds_iff.mp hp
  have hv := signed_step (c := c) (δ := δ) h.acceleration (start_speed hs)
    (fun t ht htδ => hpδ (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht]))
  have hb := signed_step (f := fun t => B (path s) t - F)
    (g := V (path s)) (fun t => (h.rate t).sub_const F) (sub_eq_zero.mpr (start_flux hs)) hv
  exact ⟨δ,hδ,fun t ht htδ => ⟨hv t ht htδ, hb t ht htδ⟩⟩

end SeedCore.V5.LightU

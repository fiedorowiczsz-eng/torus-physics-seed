import SeedCore.V5.YangMills.B1RestrictLayer
import SeedCore.V5.YangMills.B1RestrictNoGo
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Natychmiastowe opuszczenie zerowego strumienia

Sprawdzamy konieczny warunek na dowolnym niejednopunktowym przedziale
zawierającym chwilę zerową. Dla warstwy z ładunkiem pojawia się niezerowy
strumień na wskazanej plakietce w dowolnie małym czasie dodatnim.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


theorem stationary_test {f : ℝ → ℝ} {a b d t : ℝ} (hab : a < b)
    (ht : t ∈ Set.Icc a b) (hd : HasDerivAt f d t)
    (h : ∀ s ∈ Set.Icc a b, f s = 0) : d = 0 := by
  have hc : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) d (Set.Icc a b) t :=
    hd.hasDerivWithinAt.congr_of_mem (fun s hs => (h s hs).symm) ht
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hc
    (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

theorem positive_departure {f : ℝ → ℝ} (h₀ : f 0 = 0)
    (h : ∀ b : ℝ, 0 < b → ¬∀ s ∈ Set.Icc 0 b, f s = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ f t ≠ 0 := by
  by_contra! hh
  apply h (ε / 2) (by linarith)
  rintro t ⟨hl,hr⟩
  rcases hl.eq_or_lt with he | hp
  · rwa [← he]
  · exact hh t hp (by linarith)

theorem speed_departure {f : ℝ → ℝ} {d : ℝ} (h₀ : f 0 = 0)
    (hd : HasDerivAt f d 0) (hn : d ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ f t ≠ 0 :=
  positive_departure h₀
    (fun _ hb h => hn (stationary_test hb ⟨le_rfl,hb.le⟩ hd h)) hε

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r q : ℝ}

theorem flux_initial_current {A E J : ℝ → LinkArray n}
    (hA : ∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t)
    (hE : ∀ t a x, HasDerivAt (fun s => E s a x) (magnetic (A t) a x - J t a x) t)
    (h₀ : flux (A 0) = 0) {a b : Fin 3} {x : Sites n}
    (hJ : flux (J 0) a b x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ flux (A t) a b x ≠ 0 := by
  apply positive_departure (f := fun t => flux (A t) a b x) (by rw [h₀]; rfl) _ hε
  intro c hc hf
  have he (t) (ht : t ∈ Set.Icc 0 c) : flux (E t) a b x = 0 := by
    have hh := stationary_test hc ht (flux_derivative (A := A) (D := -E t) (hA t) a b x) hf
    simpa only [flux_neg, Pi.neg_apply, neg_eq_zero] using hh
  have hh := stationary_test hc ⟨le_rfl,hc.le⟩
    (flux_derivative (A := E) (D := magnetic (A 0) - J 0) (hE 0) a b x) he
  rw [(magnetic_eq_zero_iff _).mpr h₀, zero_sub, flux_neg] at hh
  exact hJ (neg_eq_zero.mp hh)

theorem layer_immediate (hq : q ≠ 0) (h : 1 < n 0) {s : ℝ → State n}
    (hs : oneFlowFields m r q layerBackground (chargeLayer,0,0) s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ flux (s t).2.1 2 0 0 ≠ 0 := by
  refine flux_initial_current (A := fun t => (s t).2.1) (E := fun t => (s t).2.2)
    (J := fun t => q • diracWilsonCurrent r q (s t).2.1 (s t).1)
    hs.2.1.2.1 hs.2.1.2.2 ?_ ?_ hε
  · rw [hs.1]
    funext a b x
    exact flux_zero a b x
  · rw [hs.1]
    change flux (q • diracWilsonCurrent r q 0 (chargeLayer (n := n))) 2 0 0 ≠ 0
    rw [chargeLayer_curl h]
    exact hq

end SeedCore.V5.B1Restrict

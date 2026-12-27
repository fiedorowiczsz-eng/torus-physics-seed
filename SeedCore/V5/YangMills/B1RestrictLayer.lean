import SeedCore.V5.YangMills.B1RestrictFlat
import SeedCore.V5.YangMills.B1RestrictOneFlow

/-!
# Niewystarczalność płaskich danych startowych w samej gałęzi +q

Prąd warstwy rozbudza strumień mimo A=E=0 na starcie. W całej trajektorii
zachowujemy dokładne pięć warunków OneFlow, w tym tło punktowe.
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


open SeedCore.L4_DiracWilsonWellPosed (coupledInitPsi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q : ℝ}

def chargeLayer (x : Sites n) : DiracSpinor :=
  if x 0 = 0 then coupledInitPsi x else 0

def layerBackground (x : Sites n) : ℝ := diracDensity (chargeLayer x)

theorem layerBackground_start (q : ℝ) :
    gaussDW (n := n) q layerBackground chargeLayer 0 = 0 := by
  funext x
  simp [gaussDW, divergence, diff, layerBackground]

theorem chargeLayer_curl (h : 1 < n 0) (r q : ℝ) :
    flux (q • diracWilsonCurrent (n := n) r q 0 chargeLayer) 2 0 0 = q := by
  have h1 : (1 : Fin (n 0)) ≠ 0 := by
    intro he
    have hh := congrArg Fin.val he
    rw [Fin.val_one', Nat.mod_eq_of_lt h, Fin.val_zero] at hh
    exact Nat.one_ne_zero hh
  have h0 : chargeLayer (0 : Sites n) = coupledInitPsi (0 : Sites n) := by
    simp [chargeLayer, coupledInitPsi]
  have ha : chargeLayer (after 2 (0 : Sites n)) = coupledInitPsi (0 : Sites n) := by
    simp [chargeLayer, after, coupledInitPsi]
  have hb : chargeLayer (after 0 (0 : Sites n)) = 0 := by simp [chargeLayer, after, h1]
  have hc : chargeLayer (after 0 (after 2 (0 : Sites n))) = 0 := by
    simp [chargeLayer, after, h1]
  have hd : chargeLayer (after 2 (after 0 (0 : Sites n))) = 0 := by
    simp [chargeLayer, after, h1]
  simp only [flux, Pi.smul_apply, smul_eq_mul, diracWilsonCurrent, diracCurrent,
    chiralLinkCurrent, wilsonLinkCurrent, gridLink_zero, h0, ha, hb, hc, hd]
  simp [coupledInitPsi, pauli, linearStep, pairInner]

theorem charged_flux_iff {m r q : ℝ} {D : ℝ → DiracField n} {A E : ℝ → LinkArray n}
    (hd : DiracMaxwellDynamics m r q D A E) :
    (∀ t, flux (A t) = 0) ↔
      flux (A 0) = 0 ∧ flux (E 0) = 0 ∧
        ∀ t, flux (q • diracWilsonCurrent r q (A t) (D t)) = 0 :=
  zero_flux_trajectory_iff (A := A) (E := E)
    (J := fun t => q • diracWilsonCurrent r q (A t) (D t)) hd.2.1 hd.2.2

theorem charged_layer_nonflat {m r : ℝ} (hq : q ≠ 0) (h : 1 < n 0) {s : ℝ → State n}
    (hs : oneFlowFields m r q layerBackground (chargeLayer,0,0) s) :
    ∃ t, flux (s t).2.1 ≠ 0 := by
  by_contra! hf
  have hh := ((charged_flux_iff hs.2.1).mp hf).2.2 0
  rw [hs.1] at hh
  have he := chargeLayer_curl h r q
  change flux (q • diracWilsonCurrent r q 0 (chargeLayer (n := n))) = 0 at hh
  rw [hh] at he
  exact hq he.symm

/-- Rzeczywista globalna trajektoria o zerowych polach startowych,
która nie spełnia nawet osiowych równań Wilsona. -/
theorem charged_layer_example (hu : normSq u = 1) (hq : q ≠ 0) (h : 1 < n 0) (m r : ℝ) :
    ∃ s : ℝ → State n,
      oneFlowFields m r q layerBackground (chargeLayer,0,0) s ∧
      (∃ t, flux (s t).2.1 ≠ 0) ∧
      ¬hamiltonPath (compactEnergy u m r 0 q) (fun t => join u 0 (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  obtain ⟨s,⟨hs,_⟩,_⟩ := plus_global (n := n) hu m r q layerBackground
    (chargeLayer,0,0) (layerBackground_start q)
  have he := charged_layer_nonflat hq h hs
  have hd := (embedded_single_iff hu m r q (fun t => (s t).2.1) (fun t => (s t).2.2)
    (fun t => (s t).1)).mpr hs.2.1
  refine ⟨s,hs,he,fun hw => ?_⟩
  obtain ⟨t,ht⟩ := he
  exact ht ((simultaneous_iff hu hq hd).mp hw t)

end SeedCore.V5.B1Restrict

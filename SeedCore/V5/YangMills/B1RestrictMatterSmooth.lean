import SeedCore.V5.YangMills.B1RestrictRegular

/-!
# Regularność pełnej energii Higgsa i Jackiwa–Rebbiego

Współrzędne niezależne, bez zamrażania Higgsa ani zakładania zachowania
podprzestrzeni. Dowód używa bezpośrednio operatora JR z L5.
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


open scoped Matrix.Norms.Elementwise

namespace Regular

abbrev Config (n : Fin 3 → ℕ) :=
  NonAbelianLinks n 2 × (Sites n → Mat2) × DoubletField n

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable {U : X → NonAbelianLinks n 2} {Φ : X → Sites n → Mat2}
variable {ψ : X → Sites n → Fin 2 → SeedPair} {Ψ : X → DoubletField n}

theorem cscale (a : ℂ) {f : X → SeedPair} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun z => a • f z) :=
  (contDiff_const (c := a)).smul hf

theorem weyl (hU : ContDiff ℝ k U) (hψ : ∀ x i, ContDiff ℝ k (fun z => ψ z x i))
    (s : ℝ) (x : Sites n) (i : Fin 2) :
    ContDiff ℝ k (fun z => jrWeylKin s (U z) (ψ z) x i) := by
  simp only [jrWeylKin, jrCovDiff]
  refine ContDiff.sum fun a _ => ?_
  have hp := act (g := fun z => ψ z (after a x)) (contDiff_pi.mp (contDiff_pi.mp hU a) x)
    (hψ (after a x)) i
  have hm := act (g := fun z => ψ z (before a x))
    (adj (contDiff_pi.mp (contDiff_pi.mp hU a) (before a x))) (hψ (before a x)) i
  exact cscale (-(s : ℂ) * Complex.I) (sigma (cscale (1 / 2) (hp.sub hm)) a)

theorem lap (hU : ContDiff ℝ k U) (hψ : ∀ x i, ContDiff ℝ k (fun z => ψ z x i))
    (x : Sites n) (i : Fin 2) :
    ContDiff ℝ k (fun z => jrWilsonLap (U z) (ψ z) x i) := by
  simp only [jrWilsonLap]
  refine ContDiff.sum fun a _ => ?_
  have hp := act (g := fun z => ψ z (after a x)) (contDiff_pi.mp (contDiff_pi.mp hU a) x)
    (hψ (after a x)) i
  have hm := act (g := fun z => ψ z (before a x))
    (adj (contDiff_pi.mp (contDiff_pi.mp hU a) (before a x))) (hψ (before a x)) i
  exact ((cscale 2 (hψ x i)).sub hp).sub hm

set_option maxHeartbeats 600000 in
theorem jr (m r gY : ℝ) (hU : ContDiff ℝ k U) (hΦ : ContDiff ℝ k Φ)
    (hΨ : ContDiff ℝ k Ψ) :
    ContDiff ℝ k (fun z => jrDiracH m r gY (U z) (Φ z) (Ψ z)) := by
  let L := fun z x i => (Ψ z x i).1
  let R := fun z x i => (Ψ z x i).2
  have hl (x i) : ContDiff ℝ k (fun z => L z x i) :=
    (contDiff_pi.mp (contDiff_pi.mp hΨ x) i).fst
  have hr (x i) : ContDiff ℝ k (fun z => R z x i) :=
    (contDiff_pi.mp (contDiff_pi.mp hΨ x) i).snd
  refine contDiff_pi.mpr fun x => contDiff_pi.mpr fun i => ?_
  simp only [jrDiracH]
  have hl' := act (g := fun z => L z x) (contDiff_pi.mp hΦ x) (hl x) i
  have hr' := act (g := fun z => R z x) (contDiff_pi.mp hΦ x) (hr x) i
  have hw₁ := (weyl hU (ψ := L) hl 1 x i).add (cscale m (hr x i))
  have hw₂ := (weyl hU (ψ := R) hr (-1) x i).add (cscale m (hl x i))
  exact ContDiff.prodMk
    ((hw₁.add (cscale ((r / 2 : ℝ) : ℂ) (lap hU (ψ := R) hr x i))).add
      (cscale (-(gY : ℂ) * Complex.I) hr'))
    ((hw₂.add (cscale ((r / 2 : ℝ) : ℂ) (lap hU (ψ := L) hl x i))).add
      (cscale ((gY : ℂ) * Complex.I) hl'))

theorem matter (lam v m r gY : ℝ) (hU : ContDiff ℝ k U) (hΦ : ContDiff ℝ k Φ)
    (hΨ : ContDiff ℝ k Ψ) :
    ContDiff ℝ k (fun z => higgsMatter lam v m r gY (U z) (Φ z) (Ψ z)) := by
  unfold higgsMatter higgsSpatial higgsPotential jrEnergy
  refine ContDiff.add (ContDiff.add ?_ ?_) ?_
  · refine ContDiff.sum fun a _ => ContDiff.sum fun x _ => ?_
    have hl := contDiff_pi.mp (contDiff_pi.mp hU a) x
    have hh := (product (product hl (contDiff_pi.mp hΦ (after a x))) (adj hl)).sub
      (contDiff_pi.mp hΦ x)
    exact (colour hh hh).div_const 2
  · refine ContDiff.sum fun x _ => ?_
    have ht := contDiff_pi.mp hΦ x
    exact contDiff_const.mul (((colour ht ht).sub contDiff_const).pow 2)
  · refine ContDiff.sum fun x _ => ?_
    exact Complex.reCLM.contDiff.comp (inner (contDiff_pi.mp hΨ x)
      (contDiff_pi.mp (jr m r gY hU hΦ hΨ) x))

def interaction (lam v m r gY : ℝ) (z : Config n) : ℝ :=
  higgsMatter lam v m r gY z.1 z.2.1 z.2.2

theorem interaction_smooth (k : ℕ) (lam v m r gY : ℝ) :
    ContDiff ℝ k (interaction (n := n) lam v m r gY) :=
  matter lam v m r gY contDiff_fst contDiff_snd.fst contDiff_snd.snd

end Regular

end SeedCore.V5.B1Restrict

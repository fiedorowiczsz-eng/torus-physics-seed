import SeedCore.V5.Witness.UniSignsCommon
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

namespace SeedCore.V5.SignLock

open SeedCore.V5.Product SeedCore.V5.Product.Flavour SeedCore.V5.SpinU SeedCore.V5.PullGrid
open SeedCore.V5.B1Restrict (axis currentAligned densityAligned scalarBalanced)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings} {b : Mode} {q : ℝ}

open SeedCore.V5
open SeedCore.V5.B1Restrict (halfBranch capEnergy capMagnetic capEnergy_iff capMagnetic_iff cap_lift_iff)
open SeedCore.V5.B1Bridge (axisPath G)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open Filter hiding join pi
open Topology
open Real (pi)

variable {h : Even (n 0)} {v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n} {u : SeedPair}

/-- For the same massless Hamiltonian on any even first period, the
two experiments differ by an electric kick. Neither begins with flux. -/
theorem comparison (h : Even (n 0)) (b : Mode) (q : ℝ) (hq : q ≠ 0)
    (hl : 0 ≤ lam) (hv : lam = 0 ∨ scale^2 = 1) (M : ℝ) :
    let d := PairN.params lam scale hl
    (∃! z, Exact h d b q 0 z ∧ Excitation h d b q z ∧
      ∀ u, normSq u = 1 →
        (8*q^2 ≤ pi^2 → Capped u q d z) ∧ ¬ B1Bridge.motion d q (old u q z)) ∧
    ∃ v, ∃! z : ℝ → Duo n, Exact h d b q v z ∧ signal (z 0) = 0 ∧
      signal (z (pi/4)) = LightU.largeFlux q M ∧ (∀ᶠ t in 𝓝 (pi/4), Above q M (z t)) ∧
      ∀ u, normSq u = 1 → ¬ B1Bridge.motion d q (old u q z) ∧
        ¬ B1General.motion d (capEnergy q) q (old u q z) := by
  dsimp only
  obtain ⟨⟨w,⟨hw,he⟩,_⟩,v,y,⟨hy,h₀,hh,ho,ht⟩,_⟩ :=
    both (c := PairN.params lam scale hl) h b rfl rfl rfl hv hq M
  refine ⟨⟨w,⟨hw,he,?_⟩,fun x hx =>
      hw.full.pair.certified.unique x hx.1.full.pair.certified.start
        hx.1.full.pair.certified.evolves⟩,
    v,y,⟨hy,h₀,hh,ht,?_⟩,fun x hx =>
      hy.full.pair.certified.unique x hx.1.full.pair.certified.start
        hx.1.full.pair.certified.evolves⟩
  · intro u hu
    have hex := he.signed.exists
    exact ⟨fun hs => hw.cap hu hq hv (by nlinarith only [hs]),
      hw.wilson_fails hu hq (by obtain ⟨t,_,h⟩ := hex; exact ⟨t,h⟩)⟩
  · intro u hu
    have hn : signal (y (pi/4)) ≠ 0 := abs_pos.mp
      ((show 0 < 2*pi by positivity).trans ((le_max_right M (2*pi)).trans_lt ho.2.1))
    have hm : embeddedJRMaxwell u 0 0 0 q (PairN.paired u (readP ∘ y) (readD ∘ y))
        (fun t => (y t).1.2.1) (fun t => (y t).2.2) := hy.maxwell u hu
    refine ⟨hy.wilson_fails hu hq ⟨_,hn⟩,PairN.cap_impossible hu hq hl scale hm ?_⟩
    exact ⟨pi/4,fun hf => ho.2.2.capped_force ((capMagnetic_iff hq _).mpr hf)⟩

end SeedCore.V5.SignLock

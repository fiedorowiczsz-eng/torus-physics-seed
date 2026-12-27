import SeedCore.V5.Witness.UniWitnessFields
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

namespace SeedCore.V5.Synthesis

open SeedCore.V5.Product SeedCore.V5.SignLock SeedCore.V5.PullGrid SeedCore.V5.RadialU
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge (flux)
open SeedCore.V5.B1Restrict (densityAligned currentAligned scalarBalanced halfBranch capEnergy capMagnetic)
open SeedCore.V5.B1Bridge (axisPath G)
open Filter hiding join pi
open Topology
open Real (pi)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {h : Even (n 0)} {u : SeedPair} (hu : normSq u = 1)
  {c : Couplings} {b : Mode} {q v lam scale : ℝ} {hl : 0 ≤ lam} {z : ℝ → Duo n}

theorem realize (hy : c.gY = 0) (hv : vacuum c) (hz : ReplicatedLaunch h c b q v z) :
    Realized hu h c b q v (put hu c b q ∘ z) := by
  let d := quartet c b q
  let r := data ∘ z
  have hc : Certified d (put hu c b q (start h v)) 0 (put hu c b q ∘ z) :=
    gauge_certified d (axisGauge (fun _ => hu)) 0 hz.four.certified
  have hf (t : ℝ) : FrozenState c b q u (r t) (put hu c b q (z t)) :=
    frozen_state hu c b q hy hv _
  have hn (t : ℝ) : particles d (put hu c b q (z t)) = 2 * (parity h).degree :=
    (GaugeU.particles_invariant d (axisGauge (fun _ => hu)) 0 (companion (z t))).trans
      ((hz.four.number t).trans (hz.pair.total t))
  have hs (s : Duo n) : detector (put hu c b q s) = take u s := readAt_store hu _ (data s)
  refine ⟨hc,fun t => (GaugeU.law_iff d (axisGauge (fun _ => hu)) 0 _).mpr (hz.four.law t),
    hn,?_,?_,⟨r,congrArg data hz.pair.certified.start,hz.pair.v4,?_⟩,?_,?_,?_,
    hz.initial_rate,?_,?_,?_⟩
  · intro t
    rw [Function.comp_apply,hn]
    have hpos := (parity h).positive
    positivity
  · simp only [Function.comp_def,hs,put_potential]
    exact (embeddedJRMaxwell_iff_twoSpecies hu c.m c.r q _ _ (readP ∘ z) (readD ∘ z)).mpr hz.pair.v4
  · intro t
    obtain ⟨hP,hD⟩ := hz.pair.present t
    obtain ⟨hS,hT⟩ := hz.pair.populations t
    exact ⟨hf t,hD,hP,hz.pair.neutral t,hT,hS⟩
  · intro t
    rw [Function.comp_apply,hs,put_potential]
    have he := jrGauss_twoSpecies hu q (z t).2.2 (readP (z t)) (readD (z t))
    change jrGauss u q 0 (take u (z t),(z t).1.2.1,(z t).2.2) = 0
    funext x
    simpa [take,jrGauss] using (congrFun he x).trans (hz.pair.gauss_v4 t x)
  · rw [Function.comp_apply,put_potential,hz.potential_zero]
  · rw [Function.comp_apply,put_field,hz.signal_zero]
  · rw [Function.comp_apply,put_current hu hz]
    exact hz.initial_curl
  · rw [Function.comp_apply,put_current hu hz,hz.initial_current]
    simp [parity_zero,LightU.occupied]
  · intro hm hr t
    rw [Function.comp_apply,hs,put_potential]
    obtain ⟨h₁,h₂,h₃⟩ := ((of_replica hm hr hy hv hz).stays t).observed u hu
    exact ⟨h₂,h₁,h₃⟩

theorem initial_iff (h : Even (n 0)) (hy : c.gY = 0) (hv : vacuum c)
    (b : Mode) (q v : ℝ) (w : ℝ → World n Four) :
    Realized hu h c b q v w ↔
      w 0 = put hu c b q (start h v) ∧ Motion (quartet c b q) w := by
  constructor
  · intro r
    exact ⟨r.certified.start,r.certified.evolves⟩
  · rintro ⟨hi,hz⟩
    have e := realize hu hy hv (replicated h c b q v hy hv)
    rw [e.certified.unique w hi hz]
    exact e

end SeedCore.V5.Synthesis

import SeedCore.V5.Witness.SlabCertificate
import SeedCore.V5.Unification.UniMaxwell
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

namespace SeedCore.V5.Slab

open SeedCore.V5.Product SeedCore.V5.LightU
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.LockU SeedCore.V5.RadialU
open SeedCore.V5.B1Restrict (densityAligned currentAligned)

def state2 (w : Variables) : State2 twoSites :=
  ((up (flip w.1),up w.1),sheet w.2.1,sheet w.2.2)

def replicated (w : Variables) := storePair (state2 w)

theorem replicated_fixed (w : Variables) : Fixed (replicated w) :=
  lock_fixed _ _ _ _ _ _

theorem replicated_law (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    Law (quartet c b q) (replicated w) := by
  apply (Maxwell_law c b q (state2 w)).mpr
  funext x
  simp only [state2,twoSpeciesGauss,sheet_div,Pi.zero_apply,mul_zero,
    up,flip,(scalar_density _).2,sub_self]

theorem same_source (c : Couplings) (b : Mode) (q : ℝ) (w : Variables) :
    currentR (quartet c b q) (replicated w).1 = currentR (duo c b q) (atRest w).1 := by
  funext a x
  rw [net_current]
  exact currentR_lock c b q (up w.1) (up (flip w.1)) (sheet w.2.1) (sheet w.2.2) 1 0 a x

/-- Two embeddings of the same, freely evolving, neutral two-species
data. The four-flavour embedding lies in the symmetry fixed set even
with nonzero Wilson coefficient. Uniqueness is in each entire theory. -/
structure Shared (c : Couplings) (b : Mode) (q : ℝ) (s : Variables)
    (w : ℝ → Variables) : Prop extends Massive c b q s w where
  full_four : Certified (quartet c b q) (replicated s) 0 (replicated ∘ w)
  fixed : ∀ t, Fixed (replicated (w t))
  law : ∀ t, Law (quartet c b q) (replicated (w t))
  pop : ∀ t, particles (quartet c b q) (replicated (w t)) = 2
  aligned : ∀ t i, densityAligned pole ((replicated (w t)).1.2.2 i) ∧
    currentAligned pole c.r (linksAt (quartet c b q) (replicated (w t)).1 i)
      ((replicated (w t)).1.2.2 i)
  sources : ∀ t, currentR (quartet c b q) (replicated (w t)).1 =
    currentR (duo c b q) (atRest (w t)).1
  energy_copies : ∀ t, energy (quartet c b q) (replicated (w t)) =
    energy (duo c b q) (atRest (w t))

theorem shared_witness {c : Couplings} {b : Mode} {q : ℝ} {s : Variables}
    {w : ℝ → Variables} (hy : c.gY = 0) (hv : vacuum c) (h : Massive c b q s w) :
    Shared c b q s w := by
  have hc := Maxwell_certificate c b q hy hv (r := state2 ∘ w) (w := state2 s)
    (congrArg state2 h.start) h.projected
  refine ⟨h,hc,fun _ => replicated_fixed _,fun _ => replicated_law _ _ _ _,?_,
    fun t i => ⟨(replicated_fixed (w t)).densityAligned i,
      (replicated_fixed (w t)).currentAligned c b q i⟩,
    fun _ => same_source _ _ _ _,?_⟩
  · intro t
    rw [replicated,storePair,state2,frozen,lock_particles,(h.populations t).1,
      (h.populations t).2]
    norm_num
  · intro t
    rw [h.energy_match]
    exact frozen_exact_energy _ _ _ _ _ _ _ hy hv

end SeedCore.V5.Slab

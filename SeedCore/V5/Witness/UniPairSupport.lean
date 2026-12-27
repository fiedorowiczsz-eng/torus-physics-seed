import SeedCore.V5.Witness.PairNWitness
import SeedCore.V5.Witness.PairNUniform
import SeedCore.V5.Unification.UniMaxwell
import SeedCore.V5.Witness.UniOutside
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

namespace SeedCore.V5.Matched

open SeedCore.V5.Product SeedCore.V5.LockU SeedCore.V5.RadialU SeedCore.V5.PairN
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.V5
open SeedCore.V5.B1Restrict (currentAligned densityAligned scalarBalanced halfBranch capEnergy)
open SeedCore.V5.B1Bridge (axisPath axisState G)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair} {q lam v : ℝ}

def trajectory (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n) (t : ℝ) :=
  frozen (P t) (D t) (A t) (E t)

theorem joined_charge (c : Couplings) (b : Mode) (q : ℝ)
    (P D : DiracField n) (A E : LinkArray n) (hu : normSq u = 1) :
    currentR (quartet c b q) (frozen P D A E).1 =
      jrChargeCurrent u c.r q (embed u q A) (join u P D) := by
  rw [jrCharge_twoSpecies hu]
  funext a x
  exact currentR_lock c b q P D A E 1 0 a x

theorem joined_law (c : Couplings) (b : Mode) (q : ℝ) (P D : DiracField n)
    (A E : LinkArray n) (hu : normSq u = 1) :
    Law (quartet c b q) (frozen P D A E) ↔ jrGauss u q 0 (join u P D,A,E) = 0 := by
  have he : jrGauss u q 0 (join u P D,A,E) = twoSpeciesGauss q D P E := by
    rw [← jrGauss_twoSpecies hu q E P D]
    funext x
    simp [jrGauss]
  rw [frozen,law_lock_iff,he]

/-- Same A,E, same projected P,D, same total norm, Hamiltonian value
and electric source as v4. The SU(2) links in III are the identity. -/
structure Realization (u : SeedPair) (c : Couplings) (b : Mode) (q : ℝ) (A₀ : LinkArray n)
    (P D : ℝ → DiracField n) (A E : ℝ → LinkArray n) : Prop where
  full : Certified (quartet c b q) (frozen layerP layerD A₀ 0) 0 (trajectory P D A E)
  inFix : ∀ t, Fixed (trajectory P D A E t)
  valid_law : ∀ t, Law (quartet c b q) (trajectory P D A E t)
  both : ∀ t, P t ≠ 0 ∧ D t ≠ 0
  aligned : ∀ t, currentAligned u 0 (embed u q (A t)) (paired u P D t) ∧
    densityAligned u (paired u P D t) ∧ scalarBalanced u c.lam c.v 0 (paired u P D t)
  copies : ∀ t i, densityAligned pole ((trajectory P D A E t).1.2.2 i) ∧
    currentAligned pole c.r (linksAt (quartet c b q) (trajectory P D A E t).1 i)
      ((trajectory P D A E t).1.2.2 i)
  norm : ∀ t, particles (quartet c b q) (trajectory P D A E t) = 2 * layerSize n
  positive : 0 < 2 * layerSize n
  current : ∀ t, currentR (quartet c b q) (trajectory P D A E t).1 =
    jrChargeCurrent u c.r q (embed u q (A t)) (paired u P D t)
  energy : ∀ t, SeedCore.V5.Product.energy (quartet c b q) (trajectory P D A E t) =
    jrCoupledEnergy u c.m c.r 0 q (paired u P D t,A t,E t)
  embedded : embeddedJRMaxwell u c.m c.r 0 q (paired u P D) A E
  projected : DiracMaxwellTwoSpecies c.m c.r q D P A E

theorem of_solution (hu : normSq u = 1) (hl : 0 ≤ lam) (hv : lam = 0 ∨ v^2 = 1) (b : Mode)
    {A₀ : LinkArray n} {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}
    (h : PairN.Solution u q A₀ P D A E) :
    Realization u (params lam v hl) b q A₀ P D A E := by
  let c := params lam v hl
  let r : ℝ → State2 n := fun t => ((D t,P t),A t,E t)
  have he : r 0 = ((layerD,layerP),A₀,0) := by
    simp only [r,h.initD,h.initP,h.initA,h.initE]
  have hf (t) : Fixed (trajectory P D A E t) := lock_fixed _ _ _ _ _ _
  refine ⟨Maxwell_certificate c b q rfl hv he h.two,hf,
    fun t => (joined_law c b q _ _ _ _ hu).mpr (h.gauss t),h.nonzero,
    aligned_of_initial hu hv h.l5 (h.split 0),
    fun t i => ⟨(hf t).densityAligned i,(hf t).currentAligned c b q i⟩,
    ?_,h.positive,fun t => joined_charge c b q _ _ _ _ hu,
    fun t => joined_exact_energy c b q _ _ _ _ rfl hv hu,h.l5,h.two⟩
  intro t
  rw [trajectory,frozen,lock_particles,(h.norms t).1,(h.norms t).2,two_mul]

end SeedCore.V5.Matched

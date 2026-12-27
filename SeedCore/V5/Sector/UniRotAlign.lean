import SeedCore.V5.Sector.UniRotation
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

open SeedCore.V5.GaugeU SeedCore.V5.LockU SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {ι : Type} [Fintype ι]

open SeedCore.V5.B1Restrict (axis colourDensity densityAligned currentAligned)
open SeedCore.L3_LatticeNonAbelian (IsUnitaryMat isUnitaryMat_conjTranspose)

theorem adj_covers {G : Mat2} (hg : IsUnitaryMat G) (K : Mat2) (hk : IsSu2Alg K) :
    ∃ L : Color, (adj hg L).val = K := by
  refine ⟨adj (isUnitaryMat_conjTranspose hg) ⟨K,hk⟩,?_⟩
  change G * (Gᴴ * K * Gᴴᴴ) * Gᴴ = K
  rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc G, ← Matrix.mul_assoc G,
    hg.2,Matrix.one_mul, Matrix.mul_assoc,hg.2,Matrix.mul_one]

theorem rotated_generator {u : SeedPair} (hu : normSq u = 1) :
    (adj (adjoint_unitary (frame_su2 hu)) (fromSeed pole)).val = blochHiggs u := by
  change _ = (fromSeed u).val
  simpa only [one_smul] using congrArg Subtype.val (adj_pole hu 1)

theorem rotated_axis {u : SeedPair} (hu : normSq u = 1) (L : Color) :
    axis u (adj (adjoint_unitary (frame_su2 hu)) L).val = axis pole L.val := by
  change trPair _ (blochHiggs u) = trPair _ _
  rw [← rotated_generator hu]
  exact trPair_conjugate (adjoint_unitary (frame_su2 hu)) _ _

theorem rotated_density {G : Mat2} (hg : IsUnitaryMat G) (L : Color) (X : IsoSpinor) :
    colourDensity (adj hg L).val (isoActSpinor G X) = colourDensity L.val X := by
  apply neg_injective
  change -(jrInner _ _).re = -(jrInner _ _).re
  rw [← charge_pair,← charge_pair,charge_gauge hg]
  exact trPair_conjugate hg _ _

theorem axis_test {u : SeedPair} (hu : normSq u = 1) {J I : Mat2 → ℝ}
    (hc : ∀ L : Color, J (adj (adjoint_unitary (frame_su2 hu)) L).val = I L.val)
    (hi : ∀ K, IsSu2Alg K → I K = axis pole K * I (blochHiggs pole)) :
    ∀ K, IsSu2Alg K → J K = axis u K * J (blochHiggs u) := by
  intro K hk
  obtain ⟨L,rfl⟩ := adj_covers (adjoint_unitary (frame_su2 hu)) K hk
  rw [hc,rotated_axis hu,← rotated_generator hu,hc]
  exact hi _ L.property

variable {u : SeedPair} (hu : normSq u = 1)

omit [Fintype ι] in
theorem aligned_rotate (d : Model ι) (s : World n ι) (i : ι)
    (hd : densityAligned pole (s.1.2.2 i))
    (hj : currentAligned pole d.c.r (linksAt d s.1 i) (s.1.2.2 i)) :
    let w := rotate d (fun _ => hu) s
    densityAligned u (w.1.2.2 i) ∧ currentAligned u d.c.r (linksAt d w.1 i) (w.1.2.2 i) := by
  let w := rotate d (fun _ => hu) s
  constructor
  · intro x
    apply axis_test hu (I := fun K => colourDensity K (s.1.2.2 i x))
      (J := fun K => colourDensity K (w.1.2.2 i x)) _ (hd x)
    intro L
    dsimp only [w]
    rw [rotated_spin]
    exact rotated_density (adjoint_unitary (frame_su2 hu)) L _
  · intro a x
    exact axis_test hu (I := fun K => jrCurrent K d.c.r (linksAt d s.1 i) (s.1.2.2 i) a x)
      (J := fun K => jrCurrent K d.c.r (linksAt d w.1 i) (w.1.2.2 i) a x)
      (colourCurrent_covariant d (axisGauge (n := n) (fun _ => hu)) 0 s.1 i a x) (hj a x)

end SeedCore.V5.Product

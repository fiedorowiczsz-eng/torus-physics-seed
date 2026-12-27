import SeedCore.V5.FaceFlux.UniFaceIdentity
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

namespace SeedCore.V5.Geometry

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ} {a b : Fin 3}

open Filter Topology
variable {s : Phase n}

theorem same_vector (c : Couplings) (r : FaceB.Side) (hs : Physical s) (B : FaceB.Faces n) :
    FaceB.drive r c (s,B) =
      (velocity s (JacB.coupled c (side r) (-1) hs B), (-1:ℝ) • JacB.curl (side r) hs s.2.1) := by
  rw [JacB.coupled,same_force,same_curl,velocity_apply]
  refine Prod.ext ?_ (_root_.neg_one_smul ℝ (FaceB.curl r s.1.1 s.2.1)).symm
  simp only [SeedCore.V5.B1Change.tangentVector,Prod.fst_add,Prod.snd_add,
    add_zero]
  rfl

theorem actual_rate (c : Couplings) (r : FaceB.Side) (hs : Physical s) (B : FaceB.Faces n)
    {z : ℝ → FaceB.Extended n} (hi : z 0 = (s,B)) (hz : FaceB.Solves r c z) :
    JacB.InitialRate c (side r) (-1) hs B (Prod.fst ∘ z) (Prod.snd ∘ z) := by
  have hp : Physical (z 0).1 := by rw [hi]; exact hs
  have hd := hz 0
  rw [hi,same_vector c r hs B] at hd
  exact ⟨congrArg Prod.fst hi,congrArg Prod.snd hi,hz.physical hp,
    ((derivative_prod_iff _ _ _).mp hd).1,((derivative_prod_iff _ _ _).mp hd).2⟩

/-- The two formulations agree on the very trajectory
used to test a proposed Gauss correction. Differentiability is needed
only at one prescribed pair of link and face arrays. -/
theorem obstruction_along_unique_solution (c : Couplings) (r : FaceB.Side)
    (x : Sites n) (R : Links n × FaceB.Faces n → Scalar n)
    (hR : DifferentiableAt ℝ R (JacB.tilted n, JacB.singleFace x)) :
    ∃ z : ℝ → FaceB.Extended n, (z 0).2 = JacB.singleFace x ∧
      (z 0).1.1.1 = JacB.tilted n ∧ (z 0).1.2.1 = 0 ∧ (z 0).1.1.2.2 = 0 ∧
      JacB.correctedLaw R (z 0).1 (z 0).2 ∧ FaceB.Equations r c z ∧
      (∀ y : ℝ → FaceB.Extended n, y 0 = z 0 → FaceB.Equations r c y → y = z) ∧
      (∀ t, Physical (z t).1 ∧ FaceB.total c (z t) = FaceB.total c (z 0)) ∧
      (∀ᶠ t in 𝓝[≠] (0 : ℝ), JacB.corrected R (z t).1 (z t).2 x ≠ 0) := by
  obtain ⟨w,hw,hu,he,hψ,hg,_,hd⟩ :=
    JacB.no_link_face_counterterm c (side r) (show (-1:ℝ) ≠ 0 by norm_num) x R hR
  obtain ⟨z,hi,hz,huniq,hphys,henergy,_⟩ := FaceB.full_system r c (w,JacB.singleFace x) hw
  have hf := actual_rate c r hw _ hi ((FaceB.equations_iff _ _ _).mp hz)
  refine ⟨z,?_,?_,?_,?_,?_,hz,?_,fun t => ⟨hphys t,?_⟩,hd _ _ hf⟩
  · rw [hi]
  · rw [hi]; exact hu
  · rw [hi]; exact he
  · rw [hi]; exact hψ
  · rw [hi]; exact hg
  · rw [hi]; exact huniq
  · rw [hi]; exact henergy t

end SeedCore.V5.Geometry

import SeedCore.V5.FaceFlux.FaceBDefect

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace SeedCore.V5.FaceB

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

/-!
Rachunek na orbicie cechowania. Końce obu ramion są tym samym węzłem
torusa. Składnik z tego węzła kasuje się po transporcie, podczas gdy
w węźle bazowym pojawia się różnica sprzężeń przez holonomię.
-/

theorem rotation_orbit (s : Side) {S T : Mat2} (hs : IsUnitaryMat S)
    (ht : IsUnitaryMat T) (K L : Color) :
    rotation s (S * Tᴴ) (carry S L - K) (carry T L - K) =
      carry (secondFrame s (S * Tᴴ)) K - carry (firstFrame s (S * Tᴴ)) K := by
  cases s with
  | right =>
    simp only [rotation_right,firstFrame,secondFrame,carry_one,map_sub,carry_mul ht,
      Matrix.mul_assoc S Tᴴ T,ht.1,Matrix.mul_one]
    abel
  | left =>
    simp only [rotation_left,firstFrame,secondFrame,carry_one,map_sub,carry_mul hs,
      conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc T Sᴴ S,hs.1,Matrix.mul_one]
    abel

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem arm_orbit (w : Fields n) (hu : ∀ a x, IsUnitaryMat (w.1 a x))
    (K : Scalar n) (a b : Fin 3) (x : Sites n) :
    arm w.1 (orbitMom w hu K).1 a b x =
      carry (w.1 a x * w.1 b (after a x)) (K (after b (after a x))) - K x := by
  simp only [arm,orbitMom,← carry_unitary,map_sub,carry_mul (hu _ _)]
  abel

theorem faceCurl_orbit (s : Side) (w : Fields n) (hu : ∀ a x, IsUnitaryMat (w.1 a x))
    (K : Scalar n) (a b : Fin 3) (x : Sites n) :
    faceCurl s w.1 (orbitMom w hu K).1 a b x =
      carry (secondFrame s (plaquette w.1 a b x)) (K x) -
      carry (firstFrame s (plaquette w.1 a b x)) (K x) := by
  rw [faceCurl,arm_orbit,arm_orbit,SeedCore.L3_LatticeHodge.after_comm a b,plaquette_arms]
  exact rotation_orbit s (isUnitaryMat_mul (hu _ _) (hu _ _))
    (isUnitaryMat_mul (hu _ _) (hu _ _)) _ _

theorem defect_pair (s : Side) (w : Fields n) (hu : ∀ a x, IsUnitaryMat (w.1 a x))
    (K : Scalar n) (a b : Fin 3) (x : Sites n) (B : Color) :
    trPair (defect s (plaquette w.1 a b x) B).val (K x).val =
      -trPair B.val (faceCurl s w.1 (orbitMom w hu K).1 a b x).val := by
  rw [faceCurl_orbit,defect,Submodule.coe_sub,Submodule.coe_sub,trPair_sub_left,
    trPair_sub,carry_pair_right,carry_pair_right,neg_sub]

theorem source_pair (s : Side) (w : Fields n) (hu : ∀ a x, IsUnitaryMat (w.1 a x))
    (K : Scalar n) (B : Faces n) :
    (∑ x, trPair (source s w.1 B x).val (K x).val) =
      -metric (curlAdj s w.1 B,0) (orbitMom w hu K) := by
  rw [metric_pairing,adjoint_pair]
  simp only [source,Submodule.coe_sum,trPair_sum,defect_pair s w hu K,Finset.sum_neg_distrib,
    pairing,curl]
  rw [Finset.sum_comm]

omit [∀ a, NeZero (n a)] in
theorem local_test (F : Sites n → Mat2) (x : Sites n) (L : Color) :
    (∑ y, trPair (F y) ((if y = x then L else (0 : Color)) : Color).val) = trPair (F x) L.val := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy,trPair]
  · simp

/-- Tożsamość dywergencji siły, niezależna od istnienia rozwiązania ODE. -/
theorem divergence_adjoint (s : Side) (w : Fields n) (hu : ∀ a x, IsUnitaryMat (w.1 a x))
    (B : Faces n) (x : Sites n) :
    covDivE w.1 (curlAdj s w.1 B) x = (source s w.1 B x).val := by
  let F : Mom n := (curlAdj s w.1 B,0)
  have he (K : Scalar n) := (flux_pair w F hu K).trans (source_pair s w hu K B).symm
  have hc : IsSu2Alg (covDivE w.1 F.1 x) := by
    change covDivE w.1 F.1 x ∈ colorSpace
    refine colorSpace.sum_mem fun a _ => colorSpace.sub_mem (F.1 a x).property ?_
    have h := (adj (isUnitaryMat_conjTranspose (hu a (before a x))) (F.1 a (before a x))).property
    simpa only [adj,conjTranspose_conjTranspose] using h
  suffices (⟨covDivE w.1 F.1 x,hc⟩ : Color) = source s w.1 B x from congrArg Subtype.val this
  apply color_ext
  intro L
  have h := he (fun y => if y = x then L else 0)
  rw [local_test,local_test (fun y => (source s w.1 B y).val)] at h
  simpa only [SeedCore.V5.B1YM.flux,F,Pi.zero_apply,bracket,Submodule.coe_zero,Matrix.mul_zero,
    Matrix.zero_mul,sub_zero,smul_zero] using h

end SeedCore.V5.FaceB

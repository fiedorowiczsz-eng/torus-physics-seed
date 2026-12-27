import SeedCore.V5.FaceFlux.FaceBAdjoint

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
Kowariancja w dokładnie tym samym lokalnym SU(2) co w 36A. Kolory
ścian są osadzone w ich wierzchołkach bazowych. Ponieważ rozszerzenie
transportu używa projekcji metrycznej, wzory działają także poza grupą.
-/

variable {n : Fin 3 → ℕ}

def act (g : Gauge n) : Electric n →L[ℝ] Electric n :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((gaugeMom g).comp (ContinuousLinearMap.inl ℝ _ _))

theorem act_apply (g : Gauge n) (B : Electric n) (a : Fin 3) (x : Sites n) :
    act g B a x = adjMap (g.unitary x) (B a x) := rfl

theorem act_surj (g : Gauge n) : Function.Surjective (act g) := by
  intro E
  obtain ⟨p,hp⟩ := gaugeMom_surj g (E,0)
  exact ⟨p.1,congrArg Prod.fst hp⟩

theorem pairing_gauge (g : Gauge n) (B E : Electric n) :
    pairing (act g B) (act g E) = pairing B E :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun x _ =>
    trPair_conjugate (g.unitary x) _ _

theorem rotation_gauge (s : Side) {G : Mat2} (hg : IsUnitaryMat G) (P : Mat2) (X Y : Color) :
    rotation s (G * P * Gᴴ) (adjMap hg X) (adjMap hg Y) =
      adjMap hg (rotation s P X Y) := by
  cases s with
  | right => rw [rotation_right,rotation_right,carry_gauge hg hg,map_sub]
  | left => rw [rotation_left,rotation_left,conjugate_dagger,carry_gauge hg hg,map_sub]

variable [∀ a, NeZero (n a)]

theorem arm_gauge (g : Gauge n) (U : Links n) (E : Electric n) (a b : Fin 3) (x : Sites n) :
    arm (nonAbelianGaugeTransform g.val U) (act g E) a b x = adjMap (g.unitary x) (arm U E a b x) := by
  rw [arm,arm,act_apply,act_apply,nonAbelianGaugeTransform,carry_gauge,map_add]

theorem faceCurl_gauge (s : Side) (g : Gauge n) (U : Links n) (E : Electric n)
    (a b : Fin 3) (x : Sites n) :
    faceCurl s (nonAbelianGaugeTransform g.val U) (act g E) a b x =
      adjMap (g.unitary x) (faceCurl s U E a b x) := by
  rw [faceCurl,faceCurl,plaquette_gauge_covariant g.val g.unitary,arm_gauge,arm_gauge,
    rotation_gauge]

theorem curl_gauge (s : Side) (g : Gauge n) (U : Links n) (E : Electric n) :
    curl s (nonAbelianGaugeTransform g.val U) (act g E) = act g (curl s U E) :=
  funext fun a => funext fun x => faceCurl_gauge s g U E a (a+1) x

theorem curlAdj_gauge (s : Side) (g : Gauge n) (U : Links n) (B : Faces n) :
    curlAdj s (nonAbelianGaugeTransform g.val U) (act g B) = act g (curlAdj s U B) := by
  apply pairing_ext
  intro V
  obtain ⟨E,rfl⟩ := act_surj g V
  rw [adjoint_pair,curl_gauge,pairing_gauge,pairing_gauge,adjoint_pair]

end SeedCore.V5.FaceB

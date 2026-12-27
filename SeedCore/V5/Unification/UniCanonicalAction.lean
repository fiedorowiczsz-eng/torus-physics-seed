import SeedCore.V5.Unification.UniForm
import SeedCore.V5.Unification.GaugeUMotion
import SeedCore.V5.YangMills.B1YMMoment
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

open SeedCore.V5.GaugeU

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]
variable (d : Model ι) (g : Gauge n) (h : Sites n → ℝ)

def reframeDirection (X : Dir n ι) : Dir n ι :=
  ((gaugeMom g X.1.1,gaugeMom g X.1.2),X.2.1,fun i x =>
    isoActSpinor (matterFrame (d.Q i) g h x) (X.2.2 i x))

theorem gauge_tangent (s : World n ι) (X : Dir n ι) :
    embedDir (transform d g h s) (reframeDirection d g h X) =
    linearWorld d g h (embedDir s X) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  funext a x
  exact linkSpeed_gauge (g.unitary x) _ _ _

theorem form_preserved (s : World n ι) (X Y : Dir n ι) :
    form d (transform d g h s) (reframeDirection d g h X) (reframeDirection d g h Y) =
      form d s X Y := by
  simp only [form,transform,reframeDirection,frameBracket_gauge,metric_gauge,
    spinArea_apply,jrInner_unitary (matterFrame_unitary _ _ _ _)]

theorem gauge_symplectic {z : ℝ → World n ι} {t : ℝ} {X : Dir n ι}
    (hd : HasDerivAt z (embedDir (z t) X) t) :
    HasDerivAt (transform d g h ∘ z)
      (embedDir (transform d g h (z t)) (reframeDirection d g h X)) t := by
  rw [gauge_tangent]
  exact (transform_hasFDerivAt d g h (z t)).comp_hasDerivAt t hd

end SeedCore.V5.Product

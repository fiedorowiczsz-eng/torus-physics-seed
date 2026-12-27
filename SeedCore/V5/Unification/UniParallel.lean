import SeedCore.V5.Unification.UniTransport
import SeedCore.V5.Unification.UniFrames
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

open SeedCore.V5.Transport

/-- Left multiplication of the colour transporter. -/
def temporalMatrix (K : Color) : Mat2 →L[ℝ] Mat2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun U => Complex.I • (K.val * U)
    map_add' := by intros; simp [Matrix.mul_add,smul_add]
    map_smul' := by
      intro c U
      simp only [RingHom.id_apply,Matrix.mul_smul,smul_comm Complex.I c] }

theorem temporal_cont (K : ℝ → Color) (hk : Continuous K) :
    Continuous (fun t => temporalMatrix (K t)) := by
  apply continuous_clm_apply.mpr
  intro U
  exact continuous_const.smul (hk.subtypeVal.mul continuous_const)

theorem colour_transport (K : ℝ → Color) (hk : Continuous K) (a : ℝ) :
    ∃ U : ℝ → Mat2, U a = 1 ∧ (∀ t, IsSU2Mat (U t)) ∧
      ∀ t, HasDerivAt U (Complex.I • ((K t).val * U t)) t := by
  let U := transport (fun t => temporalMatrix (K t)) a 1
  have he : U a = 1 := transport_start (temporal_cont K hk) _ _
  have hd (t : ℝ) : HasDerivAt U (Complex.I • ((K t).val * U t)) t :=
    transport_rate (temporal_cont K hk) _ _ _
  refine ⟨U,he,?_,hd⟩
  have hu (t : ℝ) : HasDerivAt U (linkSpeed (U t) (-(K t))) t := by
    simpa [linkSpeed] using hd t
  intro t
  have hg := fixed_on_line (f := fun u => (U u)ᴴ * U u) (fun u => gram_rate (hu u)) t a
  have hr := fixed_on_line (f := fun u => (U u).det) (fun u => det_rate (hu u)) t a
  rw [he,conjTranspose_one,Matrix.one_mul] at hg
  rw [he,Matrix.det_one] at hr
  exact ⟨hg,mul_eq_one_comm.mp hg,hr⟩

omit [∀ a, NeZero (n a)] in
theorem frame_from_potential {K : ℝ → Scalar n} {p : ℝ → Sites n → ℝ}
    (hk : Continuous K) (hp : Continuous p) (a : ℝ) :
    ∃ (g : ℝ → Gauge n) (h : ℝ → Sites n → ℝ), Rates g h K p ∧ g a = gUnit ∧ h a = 0 := by
  choose U he hu hd using fun x => colour_transport (fun t => K t x) (continuous_pi_iff.mp hk x) a
  refine ⟨fun t => ⟨fun x => U x t, fun x => hu x t⟩,fun t => ∫ s in a..t, p s,
    ⟨fun t x => hd x t,?_⟩,Subtype.ext (funext he),by simp⟩
  intro t
  exact intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt

end SeedCore.V5.Product

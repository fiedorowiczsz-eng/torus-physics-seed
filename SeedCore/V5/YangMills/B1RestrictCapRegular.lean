import SeedCore.V5.YangMills.B1RestrictC11
import SeedCore.V5.YangMills.B1RestrictCapEnergy
import SeedCore.V5.YangMills.B1RestrictCapLip

/-!
# Regularność różniczki energii zwartej z przedłużeniem

Wersja macierzowa zachowuje lokalną lipschitzowskość różniczki
także w otoczeniu dowolnych konfiguracji progowych.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


open scoped Matrix.Norms.Elementwise NNReal

namespace Regular

theorem capAngle_c11 : C11 capAngle := by
  refine ⟨capAngle_C1,?_⟩
  have hp : LipschitzWith (⟨Real.pi / 4,by positivity⟩ : ℝ≥0) capPrime := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact capPrime_lipschitz x y
  have he : fderiv ℝ capAngle = fun x => capPrime x • (1 : ℝ →L[ℝ] ℝ) := by
    funext x
    rw [(capAngle_rate x).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro a
    simp [mul_comm]
  rw [he]
  have hc : ContDiff ℝ 1 (fun c : ℝ => c • (1 : ℝ →L[ℝ] ℝ)) :=
    contDiff_id.smul_const (1 : ℝ →L[ℝ] ℝ)
  exact hc.locallyLipschitz.comp hp.locallyLipschitz

theorem cap_c11 {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] (q : ℝ) :
    C11 (capEnergy (n := n) q) :=
  regular_action capAngle_c11 q

end Regular

end SeedCore.V5.B1Restrict

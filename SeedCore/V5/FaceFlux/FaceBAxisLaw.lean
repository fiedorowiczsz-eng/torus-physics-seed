import SeedCore.V5.FaceFlux.FaceBProjection
import SeedCore.V5.FaceFlux.FaceBAxisFlow
import SeedCore.V5.YangMills.B1Gauss

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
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
Na osi i przy F = dA energia jest dokładnie energią rzeczywistego
pokrycia 36A powiększoną o stałą energię Higgsa. Hamiltonowski zapis
dotyczy tylko zredukowanych zmiennych. Pełny Gauss dodaje warunek na
gęstość w chwili początkowej. Później wynika on z równań osiowych.
-/

open SeedCore.V5

variable {n : Fin 3 → ℕ} {u : SeedPair}

theorem faceEnergy_axis (hu : normSq u = 1) (F : LinkArray n) :
    faceEnergy (axial u F) = (∑ a, ∑ x, F a x ^ 2) / 2 := by
  simp only [faceEnergy_eq,axial,Submodule.coe_smul,trPair_smul_left,trPair_smul,seed_length hu,
    mul_one,pow_two]

theorem unpack_axis (u : SeedPair) (E : LinkArray n) :
    B1Bridge.unpack (axial u E) = B1Restrict.axisLinks u E := by
  funext a x
  simp only [B1Bridge.unpack,asMatrices,axial,Submodule.coe_smul,fromSeed,
    B1Restrict.axisLinks,B1Restrict.axisSite,Complex.coe_smul]

variable [∀ a, NeZero (n a)]

theorem em_axis (hu : normSq u = 1) (A E : LinkArray n) :
    kinetic (axial u E,0) + faceEnergy (axial u (cyclicFlux A)) = emEnergy A E := by
  change faceEnergy (axial u E) + _ = _
  rw [faceEnergy_axis hu,faceEnergy_axis hu,emEnergy]
  refine congrArg (fun r : ℝ => (∑ a, ∑ x, E a x ^ 2) / 2 + r / 2) ?_
  rw [Fin.sum_univ_three,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux A 0 1 x ^ 2 +
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux A 1 2 x ^ 2 +
    SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge.flux A 2 0 x ^ 2 = _
  rw [flux_skew A 2 0 x]
  ring

theorem total_axis (hu : normSq u = 1) (c : Couplings) (ψ : DoubletField n) (A E : LinkArray n) :
    total c (axialState u ψ A E (cyclicFlux A)) =
      B1Restrict.coverEnergy u c.m c.r c.gY 1 ψ A E +
        B1Restrict.higgsPotential (n := n) c.lam c.v (B1Restrict.constantHiggs u) := by
  have hs : spatial (embed u 1 A) (fun _ => fromSeed u) = 0 := by
    simp [spatial,covariantDiff_axis hu,trPair]
  rw [total_eq,B1Restrict.coverEnergy,B1Restrict.coupled,← em_axis hu]
  change kinetic (axial u E,0) + spatial (embed u 1 A) (fun _ => fromSeed u) +
    quartic (n := n) c (fun _ => fromSeed u) + matter c (axialFields u ψ A) +
    faceEnergy (axial u (cyclicFlux A)) =
      kinetic (axial u E,0) + faceEnergy (axial u (cyclicFlux A)) +
        matter c (axialFields u ψ A) + quartic (n := n) c (fun _ => fromSeed u)
  rw [hs]
  ring

theorem axis_gauss_iff (hu : normSq u = 1) (ψ : DoubletField n) (A E F : LinkArray n) :
    GaussLaw (axialState u ψ A E F).1 ↔
      jrGauss u 1 0 (ψ,A,E) = 0 ∧ B1Restrict.densityAligned u ψ := by
  have hb : B1Restrict.axisSite (n := n) u 0 = 0 := by funext x; simp [B1Restrict.axisSite]
  have hp : asMatrices (0 : Scalar n) = 0 := by funext x; rfl
  rw [B1Bridge.gauss_iff (axial_physical hu ψ A E F),
    ← B1Restrict.gauss_axis_iff hu one_ne_zero 0 ψ A E,hb,axialState,unpack_axis,hp]
  rfl

theorem constrained_axis_iff (s : Side) (hu : normSq u = 1) {c : Couplings}
    {ψ : ℝ → DoubletField n} {A E F : ℝ → LinkArray n} (hc : Continuous A)
    (h0 : F 0 = cyclicFlux (A 0)) :
    (Equations s c (axialPath u ψ A E F) ∧
      ∀ t, GaussLaw (axialPath u ψ A E F t).1) ↔
    B1Restrict.hamiltonPath (B1Restrict.coverEnergy u c.m c.r c.gY 1) ψ A E ∧
      (∀ t, F t = cyclicFlux (A t)) ∧
      (∀ t, B1Restrict.currentAligned u c.r (embed u 1 (A t)) (ψ t)) ∧
      (∀ t, B1Restrict.scalarBalanced u c.lam c.v c.gY (ψ t)) ∧
      jrGauss u 1 0 (ψ 0,A 0,E 0) = 0 ∧ B1Restrict.densityAligned u (ψ 0) := by
  rw [B1Restrict.hamilton_cover_iff hu]
  constructor
  · rintro ⟨hd,hG⟩
    obtain ⟨hj,hf,hc',hs⟩ := (axis_consistent_iff s hu hc h0).mp hd
    exact ⟨hj,hf,hc',hs,(axis_gauss_iff hu _ _ _ _).mp (hG 0)⟩
  · rintro ⟨hj,hf,hc',hs,hG⟩
    have hd := (axis_consistent_iff (c := c) (ψ := ψ) s hu hc h0).mpr ⟨hj,hf,hc',hs⟩
    refine ⟨hd,fun t x => ?_⟩
    rw [axial_gauss_constant s hu ((equations_iff s c _).mp hd)]
    exact (axis_gauss_iff hu _ _ _ _).mpr hG x

end SeedCore.V5.FaceB

import SeedCore.V5.Unification.UniSmooth
import SeedCore.V5.Unification.LocalF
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

variable {ι : Type} [Fintype ι] {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem calibrated_model (d : Model ι) : Calibrated d n :=
  SeedCore.V5.LocalF.calibrated d (vEnergy_smooth d)

theorem local_equations (d : Model ι) (z : ℝ → World n ι) :
    LocalSystem d z ↔ Motion d z := local_iff (calibrated_model d) z

theorem scalar_link (z : ℂ) (p : Fin 2 → SeedPair) (i : Fin 2) :
    isoActPair (z • (1 : Mat2)) p i = z • p i := by
  apply Prod.ext <;> simp [isoActPair, Matrix.one_apply]

/-- At the identity colour connection each fundamental component uses
the same physical charge, without taking any logarithm of a link. -/
theorem fibre_hamiltonian (b : Mode) (m r q : ℝ) (A : LinkArray n)
    (Φ : Scalar n) (Ψ : DoubletField n) (x : Sites n) (i : Fin 2) :
    op b m r 0 (parallelLink q (fun _ _ => 1) A) Φ Ψ x i =
    diracWilsonH m r q A (fun y => Ψ y i) x := by
  simp only [op,onsiteY,Pi.add_apply,Complex.ofReal_zero,zero_smul,Pi.zero_apply,
    add_zero,parallelLink,jrDiracH,neg_zero,zero_mul,diracWilsonH,massWilsonOp,
    jrWilsonLap,jrWeylKin,weylKin,wilsonLap,jrCovDiff,covDiff,conjTranspose_smul,
    conjTranspose_one,star_star,scalar_link,one_div,add_assoc]

theorem fibre_number_current (r q : ℝ) (A : LinkArray n) (P D : DiracField n)
    (a : Fin 3) (x : Sites n) :
    jrNumberCurrent r (parallelLink q (fun _ _ => 1) A) (join pole P D) a x =
      diracWilsonCurrent r q A P a x + diracWilsonCurrent r q A D a x := by
  let z := star (gridLink q A a x)
  have he : z • (1 : Mat2) * frame pole = frame pole * diag₂ z z := by
    rw [frame_pole,one_mul,mul_one]
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [diag₂]
  have hw (V : DiracField n) : (Complex.I * (z * linkCoeff r V a x)).re =
      diracWilsonCurrent r q A V a x := by
    simpa [z] using weighted_link_current 1 r q A V a x
  rw [jrNumberCurrent,jrCurrent_eval,one_mul,parallelLink,
    jrBond_diag pole_unit he,mul_add,Complex.add_re,hw,hw]

end SeedCore.V5.Product

import SeedCore.V5.YangMills.B1YMSpatial
import SeedCore.V5.YangMills.B1YMSources

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Jawna lokalna postać równania pędu Higgsa. Współczynnik 4 przed λ
odpowiada potencjałowi λ (|Φ|² − v²)² bez dodatkowego dzielnika. -/

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem scalar_bosonic_rate (c : Couplings) (w : Fields n) (x : Sites n) (K : Color) :
    HasDerivAt (fun t => bosonic c (scalarCurve w x K t))
      (-trPair (adjointLaplacian w.1 w.2.1 x) K.val +
        4 * c.lam * (trPair (w.2.1 x).val (w.2.1 x).val - c.v ^ 2) *
          trPair (w.2.1 x).val K.val) 0 := by
  let Φ : ℝ → Scalar n := fun t => w.2.1 + t • (scalarTest x K).2
  have hd : HasDerivAt Φ (scalarTest x K).2 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).smul_const (scalarTest x K).2).const_add w.2.1).congr_deriv ?_
    exact one_smul ℝ _
  have he : Φ 0 = w.2.1 := by simp [Φ]
  have hs := (spatial_laplacian_rate w.1 hd).const_add (wilson w.1)
  have hq := quartic_rate c hd
  refine (hs.add hq).congr_deriv ?_
  rw [he]
  refine congrArg₂ (fun r s : ℝ => r+s) (congrArg Neg.neg ?_) ?_
  · rw [Finset.sum_eq_single x]
    · simp [scalarTest]
    · intro y _ h
      simp [scalarTest,h,trPair]
    · simp
  · rw [Finset.sum_eq_single x]
    · simp [scalarTest]
    · intro y _ h
      simp [scalarTest,h,trPair]
    · simp

theorem scalar_bosonic_slope (c : Couplings) (w : Fields n) (x : Sites n) (K : Color) :
    fderiv ℝ (bosonic c) w (tangent w (scalarTest x K)) =
      -trPair (adjointLaplacian w.1 w.2.1 x) K.val +
        4 * c.lam * (trPair (w.2.1 x).val (w.2.1 x).val - c.v ^ 2) *
          trPair (w.2.1 x).val K.val := by
  have hd := ((bosonic_smooth c (n := n) (k := 1)).differentiable one_ne_zero
    (scalarCurve w x K 0)).hasFDerivAt.comp_hasDerivAt 0 (scalarCurve_rate w x K)
  have he := hd.unique (scalar_bosonic_rate c w x K)
  rw [scalarCurve_zero] at he
  exact he

theorem scalar_force_local (c : Couplings) (w : Fields n) (x : Sites n) (K : Color) :
    trPair ((force c w).2 x).val K.val =
      trPair (adjointLaplacian w.1 w.2.1 x) K.val -
        4 * c.lam * (trPair (w.2.1 x).val (w.2.1 x).val - c.v ^ 2) *
          trPair (w.2.1 x).val K.val - yukawaSource c (w.2.2 x) K := by
  rw [higgs_source,scalar_bosonic_slope]
  ring

theorem scalar_equation {c : Couplings} {z : ℝ → Phase n} (hd : Evolves c z)
    (t : ℝ) (x : Sites n) (K : Color) :
    HasDerivAt (fun u => trPair ((z u).2.2 x).val K.val)
      (trPair (adjointLaplacian (z t).1.1 (z t).1.2.1 x) K.val -
        4 * c.lam * (trPair ((z t).1.2.1 x).val ((z t).1.2.1 x).val - c.v ^ 2) *
          trPair ((z t).1.2.1 x).val K.val - yukawaSource c ((z t).1.2.2 x) K) t := by
  have hp := ((derivative_prod_iff _ _ _).mp (hd t)).2
  have hπ : HasDerivAt (fun u => (z u).2.2 x) ((force c (z t).1).2 x) t :=
    hasDerivAt_pi.mp ((derivative_prod_iff _ _ _).mp hp).2 x
  have hr := trPair_rate (color_deriv_iff.mp hπ) (hasDerivAt_const t K.val)
  refine hr.congr_deriv ?_
  rw [scalar_force_local]
  simp [trPair]

end SeedCore.V5.B1YM

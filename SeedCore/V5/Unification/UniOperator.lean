import SeedCore.V5.Unification.UniData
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

theorem massOp_linear (b : Mode) : SpinLinear (massOp b) := by
  cases b
  · exact axial_linear
  · exact betaSpin_linear

theorem massOp_adjoint (b : Mode) (p d : DiracSpinor) :
    star (diracInner p (massOp b d)) = diracInner d (massOp b p) := by
  cases b
  · exact axial_hermitian p d
  · exact betaSpin_hermitian p d

theorem onsiteY_adj (b : Mode) (y : ℝ) (Φ : Color) (X Y : IsoSpinor) :
    jrInner X (onsiteY b y Φ Y) = jrInner (onsiteY b y Φ X) Y := by
  have ha := jrInner_tensor_adj (massOp_linear b) (massOp_adjoint b) Φ.val X Y
  rw [herm Φ] at ha
  rw [← jrInner_conj Y (onsiteY b y Φ X), onsiteY, onsiteY, jrInner_smul, jrInner_smul, star_mul', ← ha, star_star]
  rw [Complex.star_def, Complex.conj_ofReal, mul_comm]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem chiral_is_seed (m r y : ℝ) (U : Links n) (Φ : Scalar n) (X : DoubletField n) :
    op .chiral m r y U Φ X = jrDiracH m r y U (asMatrices Φ) X := by
  funext x
  simp only [op,Pi.add_apply, jrDiracH_hopping, onsite, Complex.ofReal_zero,
    zero_smul,add_zero,onsiteY,massOp,asMatrices]
  abel

theorem scalar_is_seed (m r y : ℝ) (U : Links n) (Φ : Scalar n) (X : DoubletField n) :
    op .scalar m r y U Φ X = scalarYukawaH m r y U (asMatrices Φ) X := by
  funext x i
  simp only [op,Pi.add_apply, onsiteY,massOp, ← onSpin_comm betaSpin_linear]
  rfl

theorem op_hermitian (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n)
    (X Y : DoubletField n) :
    (∑ x, jrInner (X x) (op b m r y U Φ Y x)) =
    ∑ x, jrInner (op b m r y U Φ X x) (Y x) := by
  have ha (u v w : IsoSpinor) : jrInner (u+v) w = jrInner u w + jrInner v w := by
    rw [← jrInner_conj, jrInner_add, star_add, jrInner_conj, jrInner_conj]
  simp only [op, Pi.add_apply, jrInner_add, ha, Finset.sum_add_distrib, onsiteY_adj]
  rw [jrDiracH_hermitian m r 0 U (asMatrices Φ) (fun x => herm (Φ x)) X Y]

theorem op_fixed_velocity (b : Mode) (m r y : ℝ) (U : Links n) (Φ : Scalar n)
    {X : ℝ → DoubletField n} {v : DoubletField n} {t : ℝ} (hd : HasDerivAt X v t) (x : Sites n) :
    IsoDeriv (fun u => op b m r y U Φ (X u) x) (op b m r y U Φ v x) t := by
  have hf (a : Sites n) : IsoDeriv (fun u => X u a) (v a) t :=
    iso_deriv_iff.mpr (hasDerivAt_pi.mp hd a)
  have hy : HasDerivAt (fun u => onsiteY b y (Φ x) (X u x)) (onsiteY b y (Φ x) (v x)) t :=
    (((isoTensor (Φ x).val).hasFDerivAt.comp_hasDerivAt t
      ((spinMap (massOp_linear b)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp hd x))).const_smul (y : ℂ))
  exact (jrDeriv_frozen m r 0 U (asMatrices Φ) hf x).add (iso_deriv_iff.mpr hy)

end SeedCore.V5.Product

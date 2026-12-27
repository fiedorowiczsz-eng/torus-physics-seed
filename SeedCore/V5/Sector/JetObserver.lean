import SeedCore.V5.Sector.JetBound
import SeedCore.V5.YangMills.B1RestrictMixed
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

namespace SeedCore.V5.Polynomial

open SeedCore.V5.Product SeedCore.V5.RadialU SeedCore.V5.Onset
open SeedCore.L5_DiracMaxwellTwoSpecies

open SeedCore.V5.B1Restrict (axis mixedDefect densityAligned currentAligned
  scalarBalanced densityAligned_iff currentAligned_iff mixed_inner_re
  axis_alg axis_self inFrame_higgs offdiag_zero_iff)

/-- The probe acts on a single reconstructed doublet. It is distinct from
the source obtained by summing over the independent flavours. -/
def colourSource (b : Mode) (K : Mat2) (X : IsoSpinor) :=
  (jrInner X (isoActSpinor K (onSpin (massOp b) X))).re

theorem colourSource_mixed {u : SeedPair} (hu : normSq u = 1) {K : Mat2}
    (hk : IsSu2Alg K) (b : Mode) (p d : DiracSpinor) :
    colourSource b K (mix u p d) =
      axis u K * (moment b p - moment b d) +
      2 * (inFrame u K 0 1 * diracInner p (massOp b d)).re := by
  rw [colourSource,onSpin_mix (Product.massOp_linear b),
    mixed_inner_re hu hk _ _ _ _ (Product.massOp_adjoint b p d)]
  rfl

variable {n : Fin 3 → ℕ} {u : SeedPair}
def Balance (c : Couplings) (b : Mode) (u : SeedPair) (X : DoubletField n) :=
  ∀ x K, IsSu2Alg K → 4*c.lam*(1-c.v^2)*axis u K + c.gY * colourSource b K (X x) = 0

theorem chiral_interpretation (c : Couplings) (X : DoubletField n) :
    Balance c .chiral u X ↔ scalarBalanced u c.lam c.v c.gY X :=
  Iff.rfl

theorem balance_iff (hu : normSq u = 1) (c : Couplings) (b : Mode) (P D : DiracField n) :
    Balance c b u (join u P D) ↔
      ∀ x, 4*c.lam*(1-c.v^2) = c.gY*(moment b (D x) - moment b (P x)) ∧
        (c.gY = 0 ∨ diracInner (P x) (massOp b (D x)) = 0) := by
  constructor
  · intro h x
    have hh := h x _ (axis_alg u)
    rw [join,colourSource_mixed hu (axis_alg u),axis_self hu,inFrame_higgs hu] at hh
    simp [diag₂] at hh
    refine ⟨by linarith, or_iff_not_imp_left.mpr fun hg => ?_⟩
    apply (offdiag_zero_iff hu _).mp
    intro K hk
    have hK := h x K hk
    rw [join,colourSource_mixed hu hk] at hK
    apply (mul_eq_zero.mp (show c.gY *
      (inFrame u K 0 1 * diracInner (P x) (massOp b (D x))).re = 0 from ?_)).resolve_left hg
    linear_combination (hK - axis u K * hh) / 2
  · intro h x K hk
    rw [join,colourSource_mixed hu hk,(h x).1]
    rcases (h x).2 with hg | hd
    · rw [hg]
      ring
    · rw [hd,mul_zero,Complex.zero_re]
      ring

end SeedCore.V5.Polynomial

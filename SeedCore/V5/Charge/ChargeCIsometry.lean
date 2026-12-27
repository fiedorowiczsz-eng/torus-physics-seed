import SeedCore.V5.Charge.ChargeCSaturation

/-!
# Rzeczywista liniowość włożenia wynikająca z prądu

Zachowanie pełnego iloczynu rzeczywistego wystarcza do liniowości
także dla włożenia w przestrzeń o większej liczbie wymiarów.
Nie zakładamy surjektywności ani ciągłości.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {ι : Type} [Fintype ι] {w : ℝ} {F : IsoSpinor → Multiplet ι}

theorem isometry_linear (hw : 0 < w)
    (hi : ∀ X Y, w * fibrePair (F X) (F Y) = (jrInner X Y).re) :
    ∃ L : IsoSpinor →ₗ[ℝ] Multiplet ι, ∀ X, L X = F X := by
  have ha (X Y : IsoSpinor) : F (X+Y) = F X + F Y := by
    let D := F (X+Y) - (F X + F Y)
    have he (Z : IsoSpinor) : fibrePair (F Z) D = 0 := by
      rw [fibre_symm]
      apply mul_left_cancel₀ hw.ne'
      rw [show D = F (X+Y) - (F X + F Y) from rfl, fibre_sub,fibre_add,mul_sub,mul_add,
        hi,hi,hi,real_pair_add,sub_self,mul_zero]
    apply sub_eq_zero.mp
    apply (fibre_zero D).mp
    calc
      fibrePair D D = fibrePair (F (X+Y)) D - (fibrePair (F X) D + fibrePair (F Y) D) := by
        rw [← fibre_add,← fibre_sub]
      _ = 0 := by rw [he,he,he,add_zero,sub_zero]
  have hs (c : ℝ) (X : IsoSpinor) : F (c • X) = c • F X := by
    let D := F (c • X) - c • F X
    have he (Z : IsoSpinor) : fibrePair (F Z) D = 0 := by
      rw [fibre_symm]
      apply mul_left_cancel₀ hw.ne'
      rw [show D = F (c • X) - c • F X from rfl, fibre_sub,fibre_scale,mul_sub,
        mul_left_comm w c,hi,hi,real_pair_scale,sub_self,mul_zero]
    apply sub_eq_zero.mp
    apply (fibre_zero D).mp
    calc
      fibrePair D D = fibrePair (F (c • X)) D - c * fibrePair (F X) D := by
        rw [← fibre_scale,← fibre_sub]
      _ = 0 := by rw [he,he,mul_zero,sub_zero]
  exact ⟨{ toFun := F, map_add' := ha, map_smul' := hs },fun _ => rfl⟩

end SeedCore.V5.ChargeC

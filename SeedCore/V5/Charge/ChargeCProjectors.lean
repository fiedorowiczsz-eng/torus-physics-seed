import SeedCore.V5.Charge.ChargeCNeutralSite

/-!
# Rzuty własne generatora o widmie zawartym w {−1, +1}

Dla hermitowskiej inwolucji na włóknie JR używamy dwóch ortogonalnych
rzutów (I ± Q)/2. Obydwa zachowują pełną reprezentację izospinu.
Neutralny stan z poprzedniego modułu zajmuje obie przestrzenie własne.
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
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_EmbeddedJRMaxwell (jrInner_conj)

structure Grading (Q : Internal) : Prop where
  colour : ColourEquivariant Q
  adj : HermitianCharge Q
  twice : ∀ X, Q (Q X) = X

def plusPart (Q : Internal) : Internal := (2 : ℂ)⁻¹ • (LinearMap.id + Q)

theorem plus_apply (Q : Internal) (X : IsoSpinor) :
    plusPart Q X = (2 : ℂ)⁻¹ • (X + Q X) := rfl

theorem parts_sum (Q : Internal) (X : IsoSpinor) :
    plusPart Q X + plusPart (-Q) X = X := by
  rw [plus_apply,plus_apply,LinearMap.neg_apply,← smul_add,
    show X + Q X + (X + -Q X) = (2 : ℂ) • X by rw [two_smul]; abel]
  exact inv_smul_smul₀ two_ne_zero _

theorem parts_sub (Q : Internal) (X : IsoSpinor) :
    plusPart Q X - plusPart (-Q) X = Q X := by
  rw [plus_apply,plus_apply,LinearMap.neg_apply,← smul_sub,
    show X + Q X - (X + -Q X) = (2 : ℂ) • Q X by rw [two_smul]; abel]
  exact inv_smul_smul₀ two_ne_zero _

variable {Q : Internal}

theorem Grading.neg (h : Grading Q) : Grading (-Q) := by
  refine ⟨?_,?_,fun X => by simp [h.twice]⟩
  · intro M hm X
    change -(Q (isoActSpinor M X)) = colourLinear M (-(Q X))
    rw [map_neg,h.colour M hm]
    rfl
  · intro X Z
    simp only [LinearMap.neg_apply,← neg_one_smul ℂ (Q _),jrInner_smul,star_mul',
      star_neg,star_one,h.adj _ _]

theorem Grading.eigen (h : Grading Q) (X : IsoSpinor) : Q (plusPart Q X) = plusPart Q X := by
  rw [plus_apply,map_smul,map_add,h.twice,add_comm]

theorem Grading.idempotent (h : Grading Q) (X : IsoSpinor) :
    plusPart Q (plusPart Q X) = plusPart Q X := by
  rw [plus_apply Q (plusPart Q X),h.eigen,← two_smul ℂ]
  exact inv_smul_smul₀ two_ne_zero _

theorem Grading.cross (h : Grading Q) (X : IsoSpinor) :
    plusPart Q (plusPart (-Q) X) = 0 := by
  have he := congrArg (plusPart Q) (parts_sum Q X)
  rw [map_add,h.idempotent] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem Grading.project_colour (h : Grading Q) (M : Mat2) (X : IsoSpinor) :
    plusPart Q (isoActSpinor M X) = isoActSpinor M (plusPart Q X) := by
  change plusPart Q (colourLinear M X) = colourLinear M (plusPart Q X)
  rw [plus_apply,plus_apply,map_smul,map_add]
  exact congrArg ((2 : ℂ)⁻¹ • ·) (congrArg (colourLinear M X + ·)
    (equivariant_matrix h.colour M X))

theorem Grading.project_self (h : Grading Q) (X Z : IsoSpinor) :
    jrInner (plusPart Q X) Z = jrInner X (plusPart Q Z) := by
  rw [← jrInner_conj,plus_apply,plus_apply,jrInner_smul,jrInner_smul,
    jrInner_add,jrInner_add,star_mul',star_add,jrInner_conj,h.adj]
  simp

theorem Grading.pair (h : Grading Q) (X Z : IsoSpinor) :
    jrInner (plusPart Q X) (plusPart Q Z) + jrInner (plusPart (-Q) X) (plusPart (-Q) Z) =
      jrInner X Z := by
  rw [h.project_self,h.neg.project_self,h.idempotent,h.neg.idempotent,← jrInner_add,parts_sum]

theorem Grading.both_occupied (h : Grading Q) (hb : BalancedInvolution Q) :
    jrDensity (plusPart Q (balancedWeyl 1 1)) = 2 ∧
    jrDensity (plusPart (-Q) (balancedWeyl 1 1)) = 2 := by
  have hp (L : Internal) (hl : Grading L) (hk : BalancedInvolution L) :
      jrDensity (plusPart L (balancedWeyl 1 1)) = 2 := by
    apply Complex.ofReal_injective
    rw [← jrInner_self,hl.project_self,hl.idempotent,plus_apply,jrInner_smul,
      jrInner_add,hk.2,jrInner_self]
    norm_num [jrDensity,Fin.sum_univ_two,balancedWeyl,diracDensity,normSq]
  exact ⟨hp Q h hb,hp (-Q) h.neg hb.negated⟩

end SeedCore.V5.ChargeC

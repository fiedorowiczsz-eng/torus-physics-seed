import SeedCore.V5.Charge.ChargeCProjectors

/-!
# Działanie SU(2) × ℝ dla dwóch przestrzeni własnych w spinie

Znaki rozróżniają sektory spinowe. W każdym znaku działa cały
fundamentalny dublet. Działanie ma rzeczywisty parametr q oraz
generator qQ w przyjętej konwencji SEED.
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

def gradedRep (Q : Internal) (q : ℝ) : ProductRep := fun G t =>
  (vectorRep q G t).comp (plusPart Q) + (vectorRep (-q) G t).comp (plusPart (-Q))

theorem graded_apply (Q : Internal) (q : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) :
    gradedRep Q q G t X =
      vectorRep q G t (plusPart Q X) + vectorRep (-q) G t (plusPart (-Q) X) := rfl

theorem graded_reverse (Q : Internal) (q : ℝ) : gradedRep (-Q) (-q) = gradedRep Q q := by
  funext G t
  apply LinearMap.ext
  intro X
  rw [graded_apply,graded_apply,neg_neg,neg_neg,add_comm]

variable {Q : Internal}

theorem Grading.project_vector (h : Grading Q) (q : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) :
    plusPart Q (vectorRep q G t X) = vectorRep q G t (plusPart Q X) := by
  rw [vector_formula,vector_formula,map_smul,h.project_colour]

theorem Grading.positive (h : Grading Q) (q : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) :
    plusPart Q (gradedRep Q q G t X) = vectorRep q G t (plusPart Q X) := by
  rw [graded_apply,map_add,h.project_vector,h.project_vector,h.idempotent,h.cross,
    map_zero,add_zero]

theorem Grading.negative (h : Grading Q) (q : ℝ) (G : Mat2) (t : ℝ) (X : IsoSpinor) :
    plusPart (-Q) (gradedRep Q q G t X) = vectorRep (-q) G t (plusPart (-Q) X) := by
  rw [← graded_reverse]
  exact h.neg.positive (-q) G t X

theorem Grading.product (h : Grading Q) (q : ℝ) : ProductAction (gradedRep Q q) := by
  constructor
  · intro G hg X
    rw [graded_apply,(vector_product q).fundamental G hg,(vector_product (-q)).fundamental G hg,
      ← h.project_colour,← h.neg.project_colour,parts_sum]
  · intro G H hg hh s t X
    rw [graded_apply,graded_apply Q q G,h.positive,h.negative,
      (vector_product q).mul G H hg hh,(vector_product (-q)).mul G H hg hh]
  · intro t X Z
    rw [← h.pair,h.positive,h.positive,h.negative,h.negative,(vector_product q).unitary,
      (vector_product (-q)).unitary,h.pair]
  · intro X
    exact ((vector_product q).cont (plusPart Q X)).add
      ((vector_product (-q)).cont (plusPart (-Q) X))

theorem graded_rate (Q : Internal) (q : ℝ) :
    Generates (gradedRep Q q 1) ((q : ℂ) • Q) := by
  intro X
  have he (s : ℝ) (Z : IsoSpinor) : HasDerivAt (fun t => vectorRep s 1 t Z)
      (Complex.I • ((s : ℂ) • Z)) 0 := by
    rw [vector_part]
    exact chiral_generator s s Z
  refine ((he q (plusPart Q X)).add (he (-q) (plusPart (-Q) X))).congr_deriv ?_
  rw [Complex.ofReal_neg,_root_.neg_smul,smul_neg,← sub_eq_add_neg,← smul_sub,
    ← smul_sub,parts_sub,LinearMap.smul_apply]

theorem graded_moment (h : Grading Q) (q : ℝ) (X : IsoSpinor) :
    chargeDensity ((q : ℂ) • Q) X =
      q * (jrDensity (plusPart Q X) - jrDensity (plusPart (-Q) X)) := by
  have hp (L : Internal) (hl : Grading L) :
      jrInner X (plusPart L X) = (jrDensity (plusPart L X) : ℂ) := by
    rw [← jrInner_self,hl.project_self,hl.idempotent]
  have he : jrInner X (Q X) = jrInner X (plusPart Q X) - jrInner X (plusPart (-Q) X) := by
    rw [← parts_sub Q X,sub_eq_add_neg,sub_eq_add_neg,jrInner_add,
      ← neg_one_smul ℂ (plusPart (-Q) X),jrInner_smul,neg_one_mul]
  rw [chargeDensity,LinearMap.smul_apply,jrInner_smul,he,hp Q h,hp (-Q) h.neg,
    ← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re]

end SeedCore.V5.ChargeC

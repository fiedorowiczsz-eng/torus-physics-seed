import SeedCore.V5.Charge.ChargeCGauss
import SeedCore.V5.YangMills.B1RestrictGauss

/-!
# Ostre kryterium neutralności dla wag Weyla

Neutralność niezerowej materii przy zerowym tle jest możliwa dokładnie,
gdy iloczyn wag nie jest dodatni. Konstruujemy świadka z oboma więzami
nawet przy zerowych pędach bosonowych. To twierdzenie o danych w jednej
chwili, bez warunku stacjonarności źródeł.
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
open SeedCore.V5.B1Restrict (gaussLaw colourDivergence colourDensity colourPair)

/-- Każda część Weyla jest osobno równomierna w izospinie. -/
def balancedWeyl (a b : ℝ) : IsoSpinor :=
  ![(((a : ℂ),0),((b : ℂ),0)), ((0,(a : ℂ)),(0,(b : ℂ)))]

theorem balanced_weights (a b : ℝ) :
    leftDensity (balancedWeyl a b) = 2*a^2 ∧ rightDensity (balancedWeyl a b) = 2*b^2 := by
  simp [leftDensity, rightDensity, balancedWeyl, Fin.sum_univ_two, normSq, two_mul]

theorem balanced_colour (a b : ℝ) (K : Mat2) :
    jrInner (balancedWeyl a b) (isoActSpinor K (balancedWeyl a b)) =
      ((a : ℂ)^2 + (b : ℂ)^2) * K.trace := by
  simp [jrInner, Fin.sum_univ_two, diracInner, pairInner, balancedWeyl, actSpinor_apply,
    Matrix.trace_fin_two]
  ring

theorem balanced_ne {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : balancedWeyl a b ≠ 0 := by
  intro he
  rcases h with ha | hb
  · have e := congrArg (fun X : IsoSpinor => (X 0).1.1) he
    exact ha (Complex.ofReal_eq_zero.mp e)
  · have e := congrArg (fun X : IsoSpinor => (X 0).2.1) he
    exact hb (Complex.ofReal_eq_zero.mp e)

theorem weight_witness {l d : ℝ} (h : l*d ≤ 0) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ l*(2*a^2) + d*(2*b^2) = 0 := by
  by_cases hl : l = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [hl]⟩
  have hn : 0 ≤ -d / l := by
    rcases lt_or_gt_of_ne hl with hneg | hpos
    · exact div_nonneg_of_nonpos (neg_nonpos.mpr (by nlinarith)) hneg.le
    · exact div_nonneg (neg_nonneg.mpr (by nlinarith)) hpos.le
  refine ⟨Real.sqrt (-d/l),1,Or.inr one_ne_zero,?_⟩
  rw [Real.sq_sqrt hn]
  field_simp
  ring

theorem weighted_zero_sign {l d L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hp : 0 < L + D) (he : l*L + d*D = 0) : l*d ≤ 0 := by
  by_contra! h
  have ht : 0 < L ∨ 0 < D := by
    by_contra! hn
    linarith
  rcases mul_pos_iff.mp h with ⟨hl,hd⟩ | ⟨hl,hd⟩
  · rcases ht with h₁ | h₂
    · linarith [mul_pos hl h₁, mul_nonneg hd.le hD]
    · linarith [mul_nonneg hl.le hL, mul_pos hd h₂]
  · rcases ht with h₁ | h₂
    · linarith [mul_neg_of_neg_of_pos hl h₁, mul_nonpos_of_nonpos_of_nonneg hd.le hD]
    · linarith [mul_nonpos_of_nonpos_of_nonneg hl.le hL, mul_neg_of_neg_of_pos hd h₂]

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem weyl_gauss_sign {l d : ℝ} {Ψ : DoubletField n} {E : LinkArray n} (hn : Ψ ≠ 0)
    (hg : abelianGauss (chiral (l : ℂ) (d : ℂ)) Ψ E = 0) : l*d ≤ 0 := by
  have ht := (gauss_total (chiral (l : ℂ) (d : ℂ)) Ψ E).symm
  simp only [hg, Pi.zero_apply, Finset.sum_const_zero, weyl_density,
    Finset.sum_add_distrib, ← Finset.mul_sum, neg_eq_zero] at ht
  have hp := jrTotalNorm_pos hn
  have he (X : IsoSpinor) : jrDensity X = leftDensity X + rightDensity X := by
    simp only [jrDensity,diracDensity,leftDensity,rightDensity, Finset.sum_add_distrib]
  simp only [he,Finset.sum_add_distrib] at hp
  apply weighted_zero_sign _ _ hp ht
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => by unfold normSq; positivity
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => by unfold normSq; positivity

theorem balanced_gauss (a b : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) :
    gaussLaw 1 0 U 0 Φ 0 (fun _ => balancedWeyl a b) := by
  intro x K hK
  simp [colourDivergence, colourDensity, colourPair, balanced_colour, hK.2]

/-- Kryterium dotyczy istnienia danych, z dowolnymi wybranymi U i Φ,
zerowym E nieabelowym, zerowym pędem Higgsa i zerowym tłem. -/
theorem both_gauss_iff (l d : ℝ) (U : NonAbelianLinks n 2) (Φ : Sites n → Mat2) :
    (∃ Ψ : DoubletField n, ∃ E : LinkArray n, Ψ ≠ 0 ∧
      abelianGauss (chiral (l : ℂ) (d : ℂ)) Ψ E = 0 ∧ gaussLaw 1 0 U 0 Φ 0 Ψ) ↔
      l*d ≤ 0 := by
  constructor
  · rintro ⟨Ψ,E,hn,hg,_⟩
    exact weyl_gauss_sign hn hg
  · intro h
    obtain ⟨a,b,hn,he⟩ := weight_witness h
    refine ⟨fun _ => balancedWeyl a b,0,fun e => balanced_ne hn (congrFun e 0),?_,
      balanced_gauss a b U Φ⟩
    funext x
    simp [abelianGauss, weyl_density, (balanced_weights a b).1, (balanced_weights a b).2,
      he, divergence,diff]

end SeedCore.V5.ChargeC

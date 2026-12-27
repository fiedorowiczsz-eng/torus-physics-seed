import SeedCore.V5.Charge.ChargeCHarmonic
import SeedCore.V5.Charge.ChargeCFibreMetric

/-!
# Prąd na jednym łączu i odwrócenie jego orientacji

Po stronie DW używamy dwóch pozycji X 0 = P i X 1 = D.
Są to etykiety gatunków. Po stronie modelu każdy X i jest całym
dubletem JR. Porównujemy oryginalne prądy SEED i Product.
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

open SeedCore.L4_DiracWilsonConservation (linkCoeff)

theorem signal_reverse (a : ℝ) (z : ℂ) (t : ℝ) :
    linkSignal a (star z) t = -linkSignal a z (-t) := by
  have he : phase a (-t) = star (phase a t) := by rw [phase,mul_neg,phase_neg]; rfl
  rw [linkSignal,linkSignal,he,star_star]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem signal_combine (q : ℝ) (z v : ℂ) (t : ℝ) :
    linkSignal (-q) z t + linkSignal q v t = linkSignal q (star z + v) t := by
  rw [linkSignal,linkSignal,linkSignal,phase_negate,star_star]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem signal_shift (q : ℝ) (z : ℂ) (s t : ℝ) :
    linkSignal q z (t-s) = linkSignal q (phase q s * z) t := by
  have he : phase q (-s) = star (phase q s) := by rw [phase,mul_neg,phase_neg]; rfl
  rw [linkSignal,linkSignal,sub_eq_add_neg,(phase_character q).add,he,star_mul',star_star,
    mul_assoc]

variable {ι : Type} [Fintype ι] {d : Model ι} {q : ℝ} {a : Fin 3}

def MatchesLink (d : Model ι) (q s : ℝ) (a : Fin 3)
    (U V : Multiplet ι) (X Y : IsoSpinor) : Prop :=
  ∀ t, d.weight * ∑ i, linkSignal (d.Q i)
        (jrInner (U i) (onSpin (hop d.c.r s a) (V i))) t =
    linkSignal (-q) (diracInner (X 0) (hop d.c.r s a (Y 0))) t +
    linkSignal q (diracInner (X 1) (hop d.c.r s a (Y 1))) t

theorem MatchesLink.reverse {U V : Multiplet ι} {X Y : IsoSpinor}
    (h : MatchesLink d q 1 a U V X Y) : MatchesLink d q (-1) a V U Y X := by
  have he (A B : IsoSpinor) : jrInner B (onSpin (hop d.c.r (-1) a) A) =
      star (jrInner A (onSpin (hop d.c.r 1 a) B)) := by
    simpa only [jrBond,conjTranspose_one,actSpinor_one] using (jrBond_adj d.c.r a 1 A B).symm
  intro t
  simp only [he,← hop_adj,signal_reverse,Finset.sum_neg_distrib,mul_neg,h (-t),neg_add]

variable {n : Fin 3 → ℕ} [∀ b, NeZero (n b)]

theorem signal_DW (r q : ℝ) (A : LinkArray n) (P : DiracField n) (a : Fin 3) (x : Sites n) :
    linkSignal q (diracInner (P x) (hop r 1 a (P (after a x)))) (A a x) =
      q * diracWilsonCurrent r q A P a x := by
  have h : diracInner (P x) (hop r 1 a (P (after a x))) = linkCoeff r P a x := by
    simp only [diracInner,hop,linkCoeff,pairInner_smul_right,pairInner_sub_right,Complex.ofReal_one]
    ring
  have he := weighted_link_current 1 r q A P a x
  rw [Complex.ofReal_one,one_mul,one_mul] at he
  rw [linkSignal,h]
  exact congrArg (q * ·) he

theorem signal_JR (d : Model ι) (Φ : Scalar n) (A : LinkArray n)
    (Ψ : ι → DoubletField n) (a : Fin 3) (x : Sites n) :
    currentR d (((fun _ _ => 1),Φ),A,Ψ) a x =
      d.weight * ∑ i, linkSignal (d.Q i)
        (jrInner (Ψ i x) (onSpin (hop d.c.r 1 a) (Ψ i (after a x)))) (A a x) := by
  simp only [currentR,jrNumberCurrent,jrCurrent_eval,Matrix.one_mul,jrBond,
    linksAt,parallelLink,actSpinor_smul,actSpinor_one,jrInner_smul,linkSignal]
  rfl

end SeedCore.V5.ChargeC

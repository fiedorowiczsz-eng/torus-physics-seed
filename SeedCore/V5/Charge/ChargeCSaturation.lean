import SeedCore.V5.Charge.ChargeCHopSquare

/-!
# Przypadek równości w teście skoku

F jest obrazem węzła badanego, G i H obrazami węzłów przed i za nim.
Zgodność rzeczywistych parowań po wybraniu częstości oraz ograniczenie
liczby z góry wystarczają do przeniesienia skoków i zachowania iloczynu
rzeczywistego. Nie zakładamy liniowości żadnej z trzech funkcji.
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

variable {ι : Type} [Fintype ι] {w q r : ℝ} {a : Fin 3} {Q : ι → ℝ}
variable {F G H : IsoSpinor → Multiplet ι}

def NumberBound (w : ℝ) (F : IsoSpinor → Multiplet ι) : Prop :=
  ∀ X, w * fibrePair (F X) (F X) ≤ (jrInner X X).re

def TestsHop (w : ℝ) (Q : ι → ℝ) (q r s : ℝ) (a : Fin 3)
    (F G : IsoSpinor → Multiplet ι) : Prop :=
  ∀ X Y, w * fibrePair (pickCharge Q q (G X)) (manyHop r s a (F Y)) =
    (jrInner X (onSpin (hop r s a) Y)).re

theorem hop_gap {s : ℝ} (hw : 0 < w) (hg : NumberBound w G)
    (ht : TestsHop w Q q r s a F G) (Y : IsoSpinor) :
    let X := onSpin (hop r s a) Y
    let V := manyHop r s a (F Y)
    let D := pickCharge Q q (G X) - V
    w * fibrePair D D ≤ w * fibrePair V V - (jrInner X X).re := by
  intro X V D
  have he : w * fibrePair (pickCharge Q q (G X)) V = (jrInner X X).re := ht X Y
  have hl := mul_le_mul_of_nonneg_left (fibre_gap Q q (G X) V) hw.le
  unfold D
  linarith only [he,hl,hg X]

theorem hop_transfer (hw : 0 < w) (hf : NumberBound w F) (hg : NumberBound w G)
    (hh : NumberBound w H) (hp : TestsHop w Q q r 1 a F G) (hm : TestsHop w Q q r (-1) a F H)
    (Y : IsoSpinor) :
    pickCharge Q q (G (onSpin (hop r 1 a) Y)) = manyHop r 1 a (F Y) ∧
    pickCharge Q q (H (onSpin (hop r (-1) a) Y)) = manyHop r (-1) a (F Y) := by
  let P := pickCharge Q q (G (onSpin (hop r 1 a) Y)) - manyHop r 1 a (F Y)
  let M := pickCharge Q q (H (onSpin (hop r (-1) a) Y)) - manyHop r (-1) a (F Y)
  have he : w * (fibrePair P P + fibrePair M M) ≤ 0 := by
    have hu := add_le_add (hop_gap hw hg hp Y) (hop_gap hw hh hm Y)
    rw [← add_sub_add_comm,← mul_add,← mul_add,many_hop_sum,iso_hop_sum] at hu
    have hle := mul_le_mul_of_nonneg_left (hf Y) (hopFactor_pos r).le
    exact hu.trans (sub_nonpos.mpr (by rw [mul_left_comm]; exact hle))
  have hz := nonpos_of_mul_nonpos_right he hw
  have ha := fibre_nonneg P
  have hb := fibre_nonneg M
  exact ⟨sub_eq_zero.mp ((fibre_zero P).mp (by linarith only [hz,ha,hb])),
    sub_eq_zero.mp ((fibre_zero M).mp (by linarith only [hz,ha,hb]))⟩

theorem hop_isometry (hw : 0 < w) (hf : NumberBound w F) (hg : NumberBound w G)
    (hh : NumberBound w H) (hp : TestsHop w Q q r 1 a F G) (hm : TestsHop w Q q r (-1) a F H)
    (X Y : IsoSpinor) : w * fibrePair (F X) (F Y) = (jrInner X Y).re := by
  obtain ⟨hu,hv⟩ := hop_transfer hw hf hg hh hp hm X
  have h := congrArg₂ (· + ·) (hp (onSpin (hop r 1 a) X) Y) (hm (onSpin (hop r (-1) a) X) Y)
  rw [hu,hv,← mul_add,many_hop_sum,iso_hop_sum,mul_left_comm] at h
  exact mul_left_cancel₀ (hopFactor_pos r).ne' h

end SeedCore.V5.ChargeC

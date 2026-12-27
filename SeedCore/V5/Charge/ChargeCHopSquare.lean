import SeedCore.V5.Charge.ChargeCFibreMetric
import SeedCore.V5.Charge.ChargeCWilson

/-!
# Dwie orientacje skoku Wilsona tworzą pełny test normy

Dla H₊ i H₋ z SEED suma H₋H₊ + H₊H₋ to 2(1+r²)I.
Tożsamość działa również dla r = ±1. Obliczamy ją dla
pojedynczego spinora, dla dwóch spinorów oraz dla całej rodziny.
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

def hopFactor (r : ℝ) : ℝ := 2 * (1 + r^2)

theorem hopFactor_pos (r : ℝ) : 0 < hopFactor r := by
  unfold hopFactor
  positivity

theorem hop_square_sum (r : ℝ) (a : Fin 3) (p : DiracSpinor) :
    hop r (-1) a (hop r 1 a p) + hop r 1 a (hop r (-1) a p) =
      (hopFactor r : ℂ) • p := by
  have he : (hopFactor r : ℂ) = 2 * (-Complex.I^2 + (r : ℂ)^2) := by
    simp [hopFactor,Complex.I_sq]
  apply Prod.ext <;>
    simp only [hop,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,pauli_smul,
      pauli_sub,pauli_sq,Complex.ofReal_one,Complex.ofReal_neg,he] <;> module

theorem hop_pair_sum (r : ℝ) (a : Fin 3) (p v : DiracSpinor) :
    (diracInner (hop r 1 a p) (hop r 1 a v)).re +
      (diracInner (hop r (-1) a p) (hop r (-1) a v)).re =
      hopFactor r * (diracInner p v).re := by
  have hm := hop_adj r a v (hop r (-1) a p)
  have he : star (diracInner v (hop r 1 a (hop r (-1) a p))) =
      diracInner (hop r (-1) a p) (hop r (-1) a v) := hm
  have hp := congrArg star (hop_adj r a (hop r 1 a p) v)
  rw [star_star] at hp
  rw [hp,← he,← Complex.add_re,← star_add,← spin_sum_right,hop_square_sum,spin_scale_right,
    Complex.star_def,Complex.conj_re]
  have hc : star (diracInner p v) = diracInner v p := by
    simp only [diracInner,pairInner,star_add,star_mul,star_star]
  rw [← hc]
  simp

theorem iso_hop_sum (r : ℝ) (a : Fin 3) (X Y : IsoSpinor) :
    (jrInner (onSpin (hop r 1 a) X) (onSpin (hop r 1 a) Y)).re +
      (jrInner (onSpin (hop r (-1) a) X) (onSpin (hop r (-1) a) Y)).re =
      hopFactor r * (jrInner X Y).re := by
  simp only [jrInner,onSpin,Complex.re_sum,← Finset.sum_add_distrib,Finset.mul_sum,hop_pair_sum]

variable {ι : Type}

def manyHop (r s : ℝ) (a : Fin 3) (X : Multiplet ι) : Multiplet ι :=
  fun i => onSpin (hop r s a) (X i)

theorem many_hop_sum [Fintype ι] (r : ℝ) (a : Fin 3) (X Y : Multiplet ι) :
    fibrePair (manyHop r 1 a X) (manyHop r 1 a Y) +
      fibrePair (manyHop r (-1) a X) (manyHop r (-1) a Y) =
      hopFactor r * fibrePair X Y := by
  simp only [fibrePair,manyHop,← Finset.sum_add_distrib,Finset.mul_sum,iso_hop_sum]

theorem many_hop_separates (r : ℝ) (a : Fin 3) {X Y : Multiplet ι}
    (hp : manyHop r 1 a X = manyHop r 1 a Y)
    (hm : manyHop r (-1) a X = manyHop r (-1) a Y) : X = Y := by
  funext i j
  apply (smul_right_inj (Complex.ofReal_ne_zero.mpr (hopFactor_pos r).ne')).mp
  rw [← hop_square_sum r a,← hop_square_sum r a]
  rw [show hop r 1 a (X i j) = hop r 1 a (Y i j) from congrFun (congrFun hp i) j,
    show hop r (-1) a (X i j) = hop r (-1) a (Y i j) from congrFun (congrFun hm i) j]

end SeedCore.V5.ChargeC

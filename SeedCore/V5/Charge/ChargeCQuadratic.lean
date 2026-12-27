import SeedCore.V5.Charge.ChargeCFibreMetric

/-!
# Oszacowania dwóch końców dla krótkiego torusa

Wszystkie iloczyny zawierają wagę modelu. Używamy tylko
nieujemności kwadratu normy, symetrii i dwuliniowości rzeczywistej.
Umożliwi to test na dwóch węzłach bez dobierania trzeciego miejsca.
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

variable {ι : Type} [Fintype ι] {w : ℝ}

def pairing (w : ℝ) (X Y : Multiplet ι) := w * fibrePair X Y

def magnitude (w : ℝ) (X : Multiplet ι) := pairing w X X

theorem pairing_symm (w : ℝ) (X Y : Multiplet ι) : pairing w X Y = pairing w Y X := by
  rw [pairing,pairing,fibre_symm]

theorem pairing_add (w : ℝ) (X Y Z : Multiplet ι) :
    pairing w (X+Y) Z = pairing w X Z + pairing w Y Z := by
  simp only [pairing,fibre_add,mul_add]

theorem pairing_sub (w : ℝ) (X Y Z : Multiplet ι) :
    pairing w (X-Y) Z = pairing w X Z - pairing w Y Z := by
  simp only [pairing,fibre_sub,mul_sub]

theorem pairing_mul (w t : ℝ) (X Y : Multiplet ι) :
    pairing w (t • X) Y = t * pairing w X Y := by
  rw [pairing,fibre_scale,mul_left_comm,pairing]

theorem magnitude_sub (w u v : ℝ) (X Y : Multiplet ι) :
    magnitude w (u • X - v • Y) =
      u^2 * magnitude w X + v^2 * magnitude w Y - 2*u*v*pairing w X Y := by
  rw [magnitude,pairing_sub,pairing_mul,pairing_mul,pairing_symm w X,pairing_symm w Y,
    pairing_sub,pairing_sub,pairing_mul,pairing_mul,pairing_mul,pairing_mul,pairing_symm w Y X]
  unfold magnitude
  ring

theorem magnitude_nonneg (hw : 0 < w) (X : Multiplet ι) : 0 ≤ magnitude w X :=
  mul_nonneg hw.le (fibre_nonneg _)

theorem weighted_square (hw : 0 < w) (u v : ℝ) (X Y : Multiplet ι) :
    0 ≤ u^2 * magnitude w X + v^2 * magnitude w Y - 2*u*v*pairing w X Y := by
  rw [← magnitude_sub]
  exact magnitude_nonneg hw _

theorem parallelogram (w : ℝ) (X Y : Multiplet ι) :
    magnitude w (X+Y) + magnitude w (X-Y) = 2 * (magnitude w X + magnitude w Y) := by
  rw [magnitude,magnitude,pairing_add,pairing_sub,pairing_symm w X (X+Y),
    pairing_symm w Y (X+Y),pairing_symm w X (X-Y),pairing_symm w Y (X-Y),
    pairing_add,pairing_add,pairing_sub,pairing_sub]
  unfold magnitude
  ring

theorem pairing_small (hw : 0 < w) (X Y : Multiplet ι) :
    2 * pairing w X Y ≤ magnitude w X + magnitude w Y ∧
    -(2 * pairing w X Y) ≤ magnitude w X + magnitude w Y := by
  constructor
  · linarith only [weighted_square hw 1 1 X Y]
  · linarith only [weighted_square hw 1 (-1) X Y]

end SeedCore.V5.ChargeC

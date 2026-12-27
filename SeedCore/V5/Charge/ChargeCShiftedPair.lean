import SeedCore.V5.Charge.ChargeCLinkTest
import SeedCore.V5.Charge.ChargeCSaturation

/-!
# Przesunięcie początku potencjału na łączu

Zgodność prądu przy dowolnym potencjale daje zgodność części
rzeczywistej po obrocie drugiego końca. Rzutuje się pierwszy koniec
na smaki o Qᵢ² = q². Parametr obrotu jest niezależny od danych.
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

def turnDW (q t : ℝ) (X : IsoSpinor) : IsoSpinor :=
  ![phase (-q) t • X 0,phase q t • X 1]

variable {ι : Type}

def turnFamily (Q : ι → ℝ) (t : ℝ) (U : Multiplet ι) : Multiplet ι :=
  fun i => phase (Q i) t • U i

theorem turnDW_start (q : ℝ) (X : IsoSpinor) : turnDW q 0 X = X := by
  funext i
  fin_cases i <;> simp [turnDW,(phase_character _).start]

theorem turnDW_add (q s t : ℝ) (X : IsoSpinor) :
    turnDW q (s+t) X = turnDW q s (turnDW q t X) := by
  funext i
  fin_cases i <;> simp [turnDW,(phase_character _).add,mul_smul]

theorem phase_jr_density (q t : ℝ) (X : IsoSpinor) :
    jrDensity (phase q t • X) = jrDensity X := by
  apply Complex.ofReal_injective
  rw [← jrInner_self,jrInner_smul,← SeedCore.L5_EmbeddedJRMaxwell.jrInner_conj X,
    jrInner_smul,star_mul',jrInner_self,← mul_assoc,mul_comm (phase q t),
    (phase_character q).unitary,one_mul,Complex.star_def,Complex.conj_ofReal]

theorem hop_spin_scale (r s : ℝ) (a : Fin 3) (z : ℂ) (p : DiracSpinor) :
    hop r s a (z • p) = z • hop r s a p := by
  simpa only [zero_smul,add_zero] using hop_linear r s a z 0 p p

theorem hop_family_phase (r s : ℝ) (a : Fin 3) (z : ℂ) (V : IsoSpinor) :
    onSpin (hop r s a) (z • V) = z • onSpin (hop r s a) V :=
  funext fun _ => hop_spin_scale _ _ _ _ _

variable [Fintype ι] {d : Model ι} {q s : ℝ} {a : Fin 3}
variable {U V : Multiplet ι} {X Y : IsoSpinor}

theorem MatchesLink.shift (h : MatchesLink d q s a U V X Y) (hq : q ≠ 0) (t : ℝ) :
    d.weight * fibrePair (pickCharge d.Q q U) (manyHop d.c.r s a (turnFamily d.Q t V)) =
      (jrInner X (onSpin (hop d.c.r s a) (turnDW q t Y))).re := by
  let Z := fun i => phase (d.Q i) t * jrInner (U i) (onSpin (hop d.c.r s a) (V i))
  let p := phase (-q) t * diracInner (X 0) (hop d.c.r s a (Y 0))
  let v := phase q t * diracInner (X 1) (hop d.c.r s a (Y 1))
  have he (u : ℝ) : (∑ i, d.weight * linkSignal (d.Q i) (Z i) u) =
      1 * linkSignal q (star p + v) u := by
    rw [← Finset.mul_sum,one_mul,← signal_combine]
    simpa only [Z,p,v,signal_shift] using h (u-t)
  have hc := signal_select hq he
  rw [one_mul,Complex.add_re,Complex.star_def,Complex.conj_re] at hc
  rw [fibre_pick,Finset.mul_sum]
  simp only [manyHop,turnFamily,hop_family_phase,jrInner_smul,mul_ite,mul_zero]
  rw [hc]
  simp only [jrInner,Fin.sum_univ_two,onSpin,turnDW,Matrix.cons_val_zero,Matrix.cons_val_one,
    hop_spin_scale,spin_scale_right,Complex.add_re,p,v]

end SeedCore.V5.ChargeC

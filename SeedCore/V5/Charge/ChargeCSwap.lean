import SeedCore.V5.Charge.ChargeCShiftedPair
import SeedCore.V5.Charge.ChargeCIsometry

/-!
# Symetryzacja próby przez zamianę gatunków

Suma obu orientacji pary wejściowej pozwala użyć samej całkowitej
liczby cząstek na dopuszczalnych danych. Podwojenie w tym dowodzie
oznacza zestawienie dwóch prób, nie dodatkowe smaki w modelu.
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

def reverseDW (X : IsoSpinor) : IsoSpinor := ![X 1,X 0]

theorem reverse_twice (X : IsoSpinor) : reverseDW (reverseDW X) = X := by
  funext i
  fin_cases i <;> rfl

theorem reverse_turn (q t : ℝ) (X : IsoSpinor) :
    reverseDW (turnDW q t X) = turnDW q (-t) (reverseDW X) := by
  funext i
  fin_cases i <;> simp [reverseDW,turnDW,phase]

theorem reverse_pair (X Y : IsoSpinor) :
    jrInner (reverseDW X) (reverseDW Y) = jrInner X Y := by
  simp only [jrInner,Fin.sum_univ_two,reverseDW,Matrix.cons_val_zero,Matrix.cons_val_one,add_comm]

theorem reverse_hop (r s : ℝ) (a : Fin 3) (Y : IsoSpinor) :
    onSpin (hop r s a) (reverseDW Y) = reverseDW (onSpin (hop r s a) Y) := by
  funext i
  fin_cases i <;> rfl

theorem turnDW_norm (q t : ℝ) (X : IsoSpinor) :
    jrInner (turnDW q t X) (turnDW q t X) = jrInner X X := by
  have he (a : ℝ) (p : DiracSpinor) :
      diracInner (phase a t • p) (phase a t • p) = diracInner p p := by
    rw [spin_scale_left,spin_scale_right,← mul_assoc,(phase_character a).unitary,one_mul]
  simp only [jrInner,Fin.sum_univ_two,turnDW,Matrix.cons_val_zero,Matrix.cons_val_one,he]

variable {ι : Type}

def twins (F : IsoSpinor → Multiplet ι) (X : IsoSpinor) : Multiplet (Bool × ι) :=
  fun i => if i.1 then F X i.2 else F (reverseDW X) i.2

def twinQ (Q : ι → ℝ) (i : Bool × ι) : ℝ :=
  if i.1 then Q i.2 else -Q i.2

def conjugateTwin (F : IsoSpinor → Multiplet ι) (Q : ι → ℝ) (q t : ℝ)
    (X : IsoSpinor) : Multiplet (Bool × ι) :=
  turnFamily (twinQ Q) t (twins F (turnDW q (-t) X))

theorem twins_zero (F : IsoSpinor → Multiplet ι) (Q : ι → ℝ) (q : ℝ) :
    conjugateTwin F Q q 0 = twins F := by
  funext X i
  rw [conjugateTwin,neg_zero,turnDW_start,turnFamily,(phase_character _).start,one_smul]

variable [Fintype ι]

theorem twins_pair (F : IsoSpinor → Multiplet ι) (X : IsoSpinor) :
    fibrePair (twins F X) (twins F X) =
      fibrePair (F X) (F X) + fibrePair (F (reverseDW X)) (F (reverseDW X)) := by
  simp [fibrePair,twins,Fintype.sum_prod_type]

theorem twins_bound {F : IsoSpinor → Multiplet ι} {w : ℝ} (h : NumberBound w (twins F))
    (Q : ι → ℝ) (q t : ℝ) : NumberBound w (conjugateTwin F Q q t) := by
  intro X
  have he := h (turnDW q (-t) X)
  rw [turnDW_norm,fibre_self] at he
  rw [fibre_self]
  simpa only [conjugateTwin,turnFamily,phase_jr_density] using he

theorem twin_decompose (Q : ι → ℝ) (q r s t : ℝ) (a : Fin 3)
    (F G : IsoSpinor → Multiplet ι) (X Y : IsoSpinor) :
    fibrePair (pickCharge (twinQ Q) q (twins G X))
      (manyHop r s a (turnFamily (twinQ Q) t (twins F Y))) =
    fibrePair (pickCharge Q q (G X)) (manyHop r s a (turnFamily Q t (F Y))) +
    fibrePair (pickCharge Q q (G (reverseDW X)))
      (manyHop r s a (turnFamily Q (-t) (F (reverseDW Y)))) := by
  have he (b : ℝ) : phase (-b) t = phase b (-t) := by simp [phase]
  simp [fibre_pick,Fintype.sum_prod_type,twins,twinQ,manyHop,turnFamily,he]

end SeedCore.V5.ChargeC

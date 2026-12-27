import SeedCore.V5.YangMills.B1YMMetric
import SeedCore.V5.YangMills.B1YMTransport

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SeedCore.V5.B1YM

open SeedCore.L0_Seed
open SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding
open SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius

/-! Trywializacja ruchu łączy. Używamy pędu elektrycznego
przy początku łącza oraz konwencji SEED A' = −E. Metryka kinetyczna jest
Ad-niezmiennicza. Własny człon komutatorowy elektryczności znika. -/

open scoped ENat

variable {n : Fin 3 → ℕ}

/-- Wektory styczne odpowiadające dowolnemu pędowi testowemu. -/
def tangent (w : Fields n) : Mom n →L[ℝ] Fields n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (fun a x => linkSpeed (w.1 a x) (p.1 a x), p.2, 0)
      map_add' := by
        intro p q
        apply Prod.ext
        · funext a x
          simp only [linkSpeed, Prod.fst_add, Pi.add_apply, Submodule.coe_add,
            Matrix.add_mul, smul_add]
        · simp
      map_smul' := by
        intro c p
        apply Prod.ext
        · funext a x
          exact linkSpeed_smul _ _ _
        · simp }

theorem tangent_apply (w : Fields n) (p : Mom n) :
    tangent w p = ((fun a x => linkSpeed (w.1 a x) (p.1 a x)), p.2, 0) := rfl

def spinDir (v : DoubletField n) : Fields n := (0,0,v)

theorem tangent_smooth {k : WithTop ℕ∞} (p : Mom n) :
    ContDiff ℝ k (fun w : Fields n => tangent w p) := by
  simp only [tangent_apply,linkSpeed]
  refine ContDiff.prodMk (contDiff_pi.mpr fun a => contDiff_pi.mpr fun x => ?_) contDiff_const
  exact ContDiff.const_smul (-Complex.I) (contDiff_const.mul
    (show ContDiff ℝ k (fun w : Fields n => w.1 a x) by fun_prop))

/-- Dopuszczalność jest wyłącznie warunkiem na łącza. Typy E, Φ i Π już
wymuszają przynależność do rzeczywistej algebry. Więz Gaussa jest osobny. -/
def Physical (s : Phase n) : Prop := ∀ a x, IsSU2Mat (s.1.1 a x)

theorem Physical.unitary {s : Phase n} (h : Physical s) (a : Fin 3) (x : Sites n) :
    IsUnitaryMat (s.1.1 a x) := adjoint_unitary (h a x)


end SeedCore.V5.B1YM

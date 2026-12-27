import SeedCore.V5.Charge.ChargeCArithmetic
import SeedCore.V5.Charge.ChargeCResults
import SeedCore.V5.Unification.UniFlavour
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius
namespace SeedCore.V5.Product

open SeedCore.V5.ChargeC SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q : ℝ}

/-- Charges +2q and −3q distinguish injection of sets with the correct local
phase periods from an actual local differentiable lift of physical data. -/
def coprimePair (c : Couplings) (b : Mode) (q : ℝ) : Model (Fin 2) :=
  {duo c b q with Q := fun i => if i = 0 then 2*q else -3*q}

theorem coprime_support (c : Couplings) (b : Mode) (hq : q ≠ 0) :
    PrimitiveSupport (coprimePair c b q) q := by
  let k : Fin 2 → ℤ := fun i => if i = 0 then 2 else -3
  refine ⟨{0,1},k,⟨0,by simp,1,by simp,?_⟩,?_,?_⟩
  · simp [coprimePair]
    nlinarith [sq_pos_of_ne_zero hq]
  · intro i _
    fin_cases i <;> norm_num [k,coprimePair]
  · rw [Finset.gcd_insert,Finset.gcd_singleton]
    norm_num [k]
    decide

theorem coprime_no_unit (c : Couplings) (b : Mode) (hq : q ≠ 0) (i : Fin 2) :
    (coprimePair c b q).Q i ≠ q ∧ (coprimePair c b q).Q i ≠ -q := by
  fin_cases i <;> simp [coprimePair] <;> constructor <;> intro h <;> apply hq <;> linarith

theorem data_vs_lift (c : Couplings) (b : Mode) (hq : q ≠ 0)
    {x y : Sites n} (hxy : x ≠ y) (U : Links n) (Φ : Scalar n) (A : LinkArray n) :
    let d := coprimePair c b q
    (∃ F : State2 n → World n (Fin 2), StateCode d q F) ∧
    (∀ i, d.Q i ≠ q ∧ d.Q i ≠ -q) ∧ ¬ ∃ R F, CovariantLift d q U Φ A R F := by
  refine ⟨(state_code_arithmetic_iff _ hq).mpr (coprime_support c b hq),
    coprime_no_unit c b hq,fun h => ?_⟩
  obtain ⟨⟨i,_,_,he,_⟩,_⟩ := (covariant_lift_iff _ hq hxy U Φ A).mp h
  exact (coprime_no_unit c b hq i).2 he

end SeedCore.V5.Product

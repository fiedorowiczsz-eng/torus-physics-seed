import SeedCore.V5.LiePotential.BchAAction
import SeedCore.V5.LiePotential.BchAChoice

/-!
# Zwarte działanie na danych osiowych z materią

Zamiast rzeczywistego a zatrzymujemy parę (U,flux a) pochodzącą
z a. Higgs, dublet JR i oba pędy zostają bez zmian. Hamiltonian i
więz Gaussa mają jednoznaczne wartości na tak zapisanych stanach.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.BchA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_HopfEmbedding
open SeedCore.V5.B1YM
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Axis

variable {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] {u : SeedPair} {q : ℝ}

abbrev Records (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (u : SeedPair) (q : ℝ) :=
  (AxisData n u q × Scalar n) × DoubletField n × LinkArray n × Scalar n

def observed (u : SeedPair) (q : ℝ) (z : State n) : Records n u q :=
  ((recordAxis u q z.1.1,z.1.2),z.2)

theorem observed_surjective (u : SeedPair) (q : ℝ) :
    Function.Surjective (observed (n := n) u q) := by
  intro p
  obtain ⟨A,hA⟩ := p.1.1.property
  exact ⟨((A,p.1.2),p.2),Prod.ext (Prod.ext (Subtype.ext hA) rfl) rfl⟩

def turn (hu : normSq u = 1) (hq : q ≠ 0) (g : Sites n → Circle) (p : Records n u q) :
    Records n u q :=
  let G := circleGauge hu g
  ((turnData hu hq g p.1.1,moveHiggs G p.1.2),moveSpin G p.2.1,p.2.2.1,moveHiggs G p.2.2.2)

theorem turn_observed (hu : normSq u = 1) (hq : q ≠ 0) (h : Sites n → ℝ) (z : State n) :
    turn hu hq (phase q h) (observed u q z) = observed u q (act hu q h z) := by
  have he : circleGauge hu (phase q h) = axialGauge hu q h := circle_of_angles hu q h
  simp only [turn,observed,act,turnData_of_angles hu hq he.symm,he]

theorem turn_identity (hu : normSq u = 1) (hq : q ≠ 0) (p : Records n u q) :
    turn hu hq 1 p = p := by
  obtain ⟨z,rfl⟩ := observed_surjective u q p
  have hz : phase q (0 : Sites n → ℝ) = 1 := by funext x; simp [phase]
  rw [← hz,turn_observed,act_zero]

theorem turn_product (hu : normSq u = 1) (hq : q ≠ 0)
    (g k : Sites n → Circle) (p : Records n u q) :
    turn hu hq (g*k) p = turn hu hq g (turn hu hq k p) := by
  obtain ⟨z,rfl⟩ := observed_surjective u q p
  obtain ⟨h,rfl⟩ := phase_surjective hq g
  obtain ⟨f,rfl⟩ := phase_surjective hq k
  rw [← phase_add,turn_observed,turn_observed,turn_observed,act_add]

abbrev recordAction (hu : normSq u = 1) (hq : q ≠ 0) :
    MulAction (Sites n → Circle) (Records n u q) where
  smul := turn hu hq
  one_smul := turn_identity hu hq
  mul_smul := turn_product hu hq

def recordedEnergy (c : Couplings) (p : Records n u q) : ℝ :=
  kinetic (axialField u p.2.2.1,p.2.2.2) + dataEnergy p.1.1 +
    fieldCost c p.1.1.val.1 p.1.2 p.2.1

def recordedConstraint (b : Sites n → ℝ) (p : Records n u q) : Sites n → ℝ :=
  axialGauss u q b p.1.2 p.2.2.2 p.2.1 0 p.2.2.1

theorem recorded_energy (hu : normSq u = 1) (q : ℝ) (c : Couplings) (z : State n) :
    recordedEnergy c (observed u q z) = hamiltonian u q c z := by
  simp only [recordedEnergy,observed,dataEnergy_axis hu]
  rfl

theorem recorded_constraint (u : SeedPair) (q : ℝ) (b : Sites n → ℝ) (z : State n) :
    recordedConstraint b (observed u q z) = constraint u q b z := rfl

theorem record_invariance (hu : normSq u = 1) (hq : q ≠ 0) (g : Sites n → Circle)
    (p : Records n u q) (c : Couplings) (b : Sites n → ℝ) :
    (turn hu hq g p).1.1.val.2 = p.1.1.val.2 ∧
    recordedEnergy c (turn hu hq g p) = recordedEnergy c p ∧
    recordedConstraint b (turn hu hq g p) = recordedConstraint b p := by
  obtain ⟨z,rfl⟩ := observed_surjective u q p
  obtain ⟨h,rfl⟩ := phase_surjective hq g
  refine ⟨rfl,?_⟩
  rw [turn_observed,recorded_energy hu,recorded_energy hu,recorded_constraint,recorded_constraint]
  exact ⟨act_energy hu q h z c,act_constraint hu q h b z⟩

end Axis

end SeedCore.V5.BchA

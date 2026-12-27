import SeedCore.V5.LiePotential.LieAEnergy

/-!
# Dwupodział przestrzeni spinowej

Warunki są lokalnymi tożsamościami macierzy. Nie zakładamy żadnego
równania na trajektorii ani nawet osiowości łączy. Wymagamy przeplatania
obu skoków z sąsiednich węzłów do ustalonego węzła.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 85000
noncomputable section

namespace SeedCore.V5.LieA

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix
open scoped Matrix.Norms.Frobenius
open SeedCore.V5.B1YM

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {c : Couplings}

structure Grading (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (c : Couplings) where
  op : Sites n → DiracSpinor →ₗ[ℂ] DiracSpinor
  square : ∀ x p, op x (op x p) = p
  isometry : ∀ x p d, diracInner (op x p) (op x d) = diracInner p d
  mass : c.m + 3*c.r = 0 ∨ ∀ x p, op x (betaSpin p) = betaSpin (op x p)
  yukawa : c.gY = 0 ∨ ∀ x p, op x (axial p) = axial (op x p)
  ahead : ∀ a x p, op x (hop c.r 1 a p) = hop c.r 1 a (op (after a x) p)
  behind : ∀ a x p, op x (hop c.r (-1) a p) = hop c.r (-1) a (op (before a x) p)

namespace Grading

variable (T : Grading n c)

theorem spin_linear (x : Sites n) : SpinLinear (T.op x) := by
  intro z w p d
  rw [map_add, map_smul, map_smul]

def atSite (x : Sites n) : IsoSpinor →ₗ[ℂ] IsoSpinor where
  toFun := onSpin (T.op x)
  map_add' X Y := funext fun i => map_add (T.op x) (X i) (Y i)
  map_smul' z X := funext fun i => map_smul (T.op x) z (X i)

def spinChange (Ψ : DoubletField n) : DoubletField n := fun x => T.atSite x (Ψ x)

theorem twice (Ψ : DoubletField n) : T.spinChange (T.spinChange Ψ) = Ψ :=
  funext fun x => funext fun i => T.square x (Ψ x i)

theorem isospin (x : Sites n) (M : Mat2) (X : IsoSpinor) :
    T.atSite x (isoActSpinor M X) = isoActSpinor M (T.atSite x X) :=
  onSpin_comm (T.spin_linear x) M X

theorem inner (x : Sites n) (X Y : IsoSpinor) :
    jrInner (T.atSite x X) (T.atSite x Y) = jrInner X Y :=
  Finset.sum_congr rfl fun i _ => T.isometry x (X i) (Y i)

theorem local_term (x : Sites n) (M : Mat2) (X : IsoSpinor) :
    T.atSite x (onsite c.m c.r c.gY M X) = onsite c.m c.r c.gY M (T.atSite x X) := by
  rw [onsite, onsite, map_add, map_smul, map_smul, isospin]
  congr 1
  · rcases T.mass with h | h
    · rw [h, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [show T.atSite x (onSpin betaSpin X) = onSpin betaSpin (T.atSite x X) from
        funext fun i => h x (X i)]
  · rcases T.yukawa with h | h
    · rw [h, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [show T.atSite x (onSpin axial X) = onSpin axial (T.atSite x X) from
        funext fun i => h x (X i)]

theorem forward (a : Fin 3) (x : Sites n) (X : IsoSpinor) :
    T.atSite x (onSpin (hop c.r 1 a) X) =
      onSpin (hop c.r 1 a) (T.atSite (after a x) X) :=
  funext fun i => T.ahead a x (X i)

theorem reverse (a : Fin 3) (x : Sites n) (X : IsoSpinor) :
    T.atSite x (onSpin (hop c.r (-1) a) X) =
      onSpin (hop c.r (-1) a) (T.atSite (before a x) X) :=
  funext fun i => T.behind a x (X i)

theorem hamiltonian_spin (U : Links n) (Φ : Sites n → Mat2) (Ψ : DoubletField n)
    (x : Sites n) :
    T.atSite x (jrDiracH c.m c.r c.gY U Φ Ψ x) =
      jrDiracH c.m c.r c.gY U Φ (T.spinChange Ψ) x := by
  rw [jrDiracH_hopping, jrDiracH_hopping, map_add, local_term, map_smul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_add, isospin, isospin, forward, reverse]
  rfl

theorem current (K : Mat2) (U : Links n) (Ψ : DoubletField n) :
    jrCurrent K c.r U (T.spinChange Ψ) = jrCurrent K c.r U Ψ := by
  funext a x
  rw [jrCurrent_eval, jrCurrent_eval]
  simp only [jrBond, Grading.spinChange, ← T.forward, ← T.isospin, T.inner]

theorem matter_eq (w : Fields n) :
    matter c (w.1,w.2.1,T.spinChange w.2.2) = matter c w := by
  refine Finset.sum_congr rfl fun x _ => ?_
  change (jrInner (T.atSite x (w.2.2 x)) (jrDiracH c.m c.r c.gY w.1
    (asMatrices w.2.1) (T.spinChange w.2.2) x)).re = _
  rw [← T.hamiltonian_spin, T.inner]

end Grading
end SeedCore.V5.LieA

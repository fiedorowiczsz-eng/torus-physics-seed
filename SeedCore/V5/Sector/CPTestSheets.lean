import SeedCore.V5.Sector.CPTestSpatial
import SeedCore.V5.YangMills.B1RestrictMixed

/-!
# Dwie warstwy o przeciwnym prądzie

Przy n₀ ≥ 3 obsadzamy płaszczyzny x₀ = 1 i x₀ = −1. Na pierwszej P ma
tylko lewą chiralność, D tylko prawą, a obie gałęzie mają spin do góry.
Na drugiej stosujemy β H_u. W chwili początkowej pełne testy gęstości
i prądu przechodzą nawet z członem Wilsona, dla każdego potencjału.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.CPTest

open SeedCore.L0_Seed
open SID_Canonical.Act0_UnifiedPrimitives (kramersAntipode)
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent
open SeedCore.L0_SpinorLorentz SeedCore.L3_LatticeNonAbelian
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.V5.B1Restrict
open Matrix
open SeedCore.L5_DiracMaxwellPhysics
open scoped Fin.CommRing

namespace Sheets

def L : DiracSpinor := ((1,0),0)
def R : DiracSpinor := (0,(1,0))

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

/-- W kolejności (D,P) pełnego stanu L5. -/
def sheet {N : ℕ} [NeZero N] (i : Fin N) : DiracSpinor × DiracSpinor :=
  if i = 1 then (R,L) else if i = -1 then (-L,R) else (0,0)

def D (x : Sites n) : DiracSpinor := (sheet (x 0)).1
def P (x : Sites n) : DiracSpinor := (sheet (x 0)).2

def data (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] : State2 n := ((D,P),0,0)

theorem one_distinct {N : ℕ} [NeZero N] (h : 2 < N) : (1 : Fin N) ≠ -(1 : Fin N) := by
  intro he
  have hh : (1 : Fin N) + 1 = 0 := (congrArg (· + 1) he).trans (neg_add_cancel _)
  have he' := congrArg Fin.val hh
  have h₁ : (1 : Fin N).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add,h₁,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at he'
  omega

theorem sheet_neg {N : ℕ} [NeZero N] (h : 2 < N) (i : Fin N) :
    sheet (-i) = (-betaSpin (sheet i).1,betaSpin (sheet i).2) := by
  have he := (one_distinct h).symm
  by_cases hp : i = 1
  · subst i
    simp [sheet,L,R,betaSpin,he]
  by_cases hm : i = -1
  · subst i
    simp [sheet,L,R,betaSpin,he]
  have h₁ : -i ≠ 1 := fun hh => hm (neg_eq_iff_eq_neg.mp hh)
  have h₂ : -i ≠ -1 := fun hh => hp (neg_injective hh)
  simp [sheet,hp,hm,h₁,h₂,betaSpin]
  rfl

theorem fixed_parity (h : 2 < n 0) : parityAxis (data n) = data n := by
  have hz : parityLinks (0 : LinkArray n) = 0 := by funext a x; simp [parityLinks]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext hz hz)
  · funext x
    change -betaSpin (sheet (-(x 0))).1 = (sheet (x 0)).1
    rw [sheet_neg h]
    simp [betaSpin]
  · funext x
    change betaSpin (sheet (-(x 0))).2 = (sheet (x 0)).2
    rw [sheet_neg h]
    rfl

theorem fixed_shift (d : Sites n) (hd : d 0 = 0) : trans d (data n) = data n := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> funext x <;>
    simp [trans,data,shiftSpin,P,D,hd]

theorem gram (x : Sites n) :
    diracDensity (P x) = diracDensity (D x) ∧ diracInner (P x) (D x) = 0 := by
  unfold P D sheet
  split_ifs <;> simp [L,R,diracDensity,normSq,diracInner,pairInner]

theorem positive :
    diracDensity (P (after 0 (0 : Sites n))) = 1 ∧
    diracDensity (D (after 0 (0 : Sites n))) = 1 := by
  simp [P,D,sheet,after,L,R,diracDensity,normSq]

theorem full_gauss (hu : normSq u = 1) (q : ℝ) (A : LinkArray n) :
    gaussLaw q 0 (embed u q A) (axisLinks u 0) (constantHiggs u) 0 (join u P D) := by
  intro x K hK
  rw [colourDivergence_axis hu,join,colour_mixed hu hK,(gram x).1,(gram x).2]
  simp [colourPair,divergence,diff]

theorem density (hu : normSq u = 1) : densityAligned u (join (n := n) u P D) :=
  (densityAligned_iff hu _ _).mpr fun x => (gram x).2

theorem same {N : ℕ} [NeZero N] (i : Fin N) (r : ℝ) (a : Fin 3) :
    mixedCoeff r a (sheet i).2 (sheet i).1 = star (mixedCoeff r a (sheet i).1 (sheet i).2) := by
  have hp : pauli a 0 = 0 := by simpa only [sub_self] using pauli_sub a 0 0
  unfold sheet
  split_ifs <;> simp [L,R,mixedCoeff,diracInner,hop,pairInner,hp]

theorem across {N : ℕ} [NeZero N] (i j : Fin N) (r : ℝ) :
    mixedCoeff r 0 (sheet i).2 (sheet j).1 = star (mixedCoeff r 0 (sheet i).1 (sheet j).2) := by
  unfold sheet
  split_ifs <;> simp [L,R,mixedCoeff,diracInner,hop,pairInner,pauli,linearStep]

theorem current (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n) :
    currentAligned u r (embed u q A) (join u P D) := by
  rw [currentAligned_iff hu]
  intro a x
  by_cases h : a = 0
  · subst a
    exact across _ _ _
  · have he : after a x 0 = x 0 := Function.update_of_ne (Ne.symm h) _ _
    simp only [P,D,he]
    exact same _ _ _

end Sheets
end SeedCore.V5.CPTest

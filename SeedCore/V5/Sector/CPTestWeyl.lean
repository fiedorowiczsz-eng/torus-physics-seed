import SeedCore.V5.Sector.CPTestCounter
import SeedCore.V5.YangMills.B1RestrictCapGlobal

/-!
# Dodatni przypadek dla półokresu. Dodatkowy warunek chiralności

Przy m = r = gY = 0 lewa i prawa składowa Weyla propagują się niezależnie
przy dowolnej historii A. Wybieramy prawą D i lewą P. Otrzymujemy z samych
danych początkowych oba warunki poprzeczne na całej prostej czasu. Ten
argument nie stosuje się do dodatniej masy ani do niezerowego r.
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

namespace Weyl

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

def left (D : DiracField n) : DiracField n := fun x => ((D x).1,0)
def right (D : DiracField n) : DiracField n := fun x => (0,(D x).2)

omit [∀ a, NeZero (n a)] in
theorem pauli_zero (a : Fin 3) : pauli a 0 = 0 := by
  simpa only [sub_self] using pauli_sub a 0 0

theorem left_H (q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonH 0 0 q A (left D) = left (diracWilsonH 0 0 q A D) := by
  funext x
  simp [diracWilsonH,massWilsonOp,left,weylKin,covDiff,pauli_zero]

theorem right_H (q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonH 0 0 q A (right D) = right (diracWilsonH 0 0 q A D) := by
  funext x
  simp [diracWilsonH,massWilsonOp,right,weylKin,covDiff,pauli_zero]

variable {q : ℝ} {D : ℝ → DiracField n} {A : ℝ → LinkArray n}

theorem left_sol (hd : SpinSol 0 0 q A D) : SpinSol 0 0 q A (fun s => left (D s)) := by
  intro t
  rw [left_H]
  apply hasDerivAt_pi.mpr
  intro x
  have hh := ((derivative_prod_iff _ _ _).mp (hasDerivAt_pi.mp (hd t) x)).1
  apply (derivative_prod_iff _ _ _).mpr
  refine ⟨hh,?_⟩
  simp only [Pi.smul_apply,left,Prod.smul_snd,smul_zero]
  exact hasDerivAt_const _ _

theorem right_sol (hd : SpinSol 0 0 q A D) : SpinSol 0 0 q A (fun s => right (D s)) := by
  intro t
  rw [right_H]
  apply hasDerivAt_pi.mpr
  intro x
  have hh := ((derivative_prod_iff _ _ _).mp (hasDerivAt_pi.mp (hd t) x)).2
  apply (derivative_prod_iff _ _ _).mpr
  refine ⟨?_,hh⟩
  simp only [Pi.smul_apply,right,Prod.smul_fst,smul_zero]
  exact hasDerivAt_const _ _

def Opposite (s : State2 n) : Prop := right s.1.1 = s.1.1 ∧ left s.1.2 = s.1.2

variable {z : ℝ → State2 n}

theorem preserved (h : TwoFlow 0 0 q z) (h₀ : Opposite (z 0)) (t : ℝ) : Opposite (z t) := by
  obtain ⟨hd,hp⟩ := spinSol_of_twoSpecies h
  exact ⟨congrFun (spinSol_unique (right_sol hd) hd h₀.1) t,
    congrFun (spinSol_unique (left_sol hp) hp h₀.2) t⟩

omit [∀ a, NeZero (n a)] in
theorem density (hu : normSq u = 1) {s : State2 n} (hs : Opposite s) :
    densityAligned u (join u s.1.2 s.1.1) := by
  rw [← hs.1,← hs.2,densityAligned_iff hu]
  intro x
  simp [left,right,diracInner,pairInner]

theorem aligned (hu : normSq u = 1) (q : ℝ) {s : State2 n} (hs : Opposite s) :
    currentAligned u 0 (embed u q s.2.1) (join u s.1.2 s.1.1) := by
  rw [← hs.1,← hs.2,currentAligned_iff hu]
  intro a x
  simp [left,right,mixedCoeff,diracInner,pairInner,hop,pauli_zero]

def jr (u : SeedPair) (s : State2 n) : JRState n := (join u s.1.2 s.1.1,s.2)

theorem embedded (hu : normSq u = 1) (hd : TwoFlow 0 0 q z) :
    embeddedJRMaxwell u 0 0 0 q (fun t => (jr u (z t)).1)
      (fun t => (z t).2.1) (fun t => (z t).2.2) :=
  (embeddedJRMaxwell_iff_twoSpecies hu 0 0 q _ _ _ _).mpr hd

theorem cap (hu : normSq u = 1) (hq : q ≠ 0) {lam v : ℝ} (hv : lam = 0 ∨ v ^ 2 = 1)
    (hd : TwoFlow 0 0 q z) (h₀ : Opposite (z 0)) (hs : capSmall u 0 0 0 q (jr u (z 0))) :
    capCanonical u lam v 0 0 0 q (fun t => (jr u (z t)).1)
      (fun t => (z t).2.1) (fun t => (z t).2.2) := by
  have hem := embedded hu hd
  refine (cap_lift_iff hu hq hem).mpr ⟨?_,fun t => aligned hu q (preserved hd h₀ t),
    fun _ => (scalarBalanced_zero hu _ _ _).mpr hv⟩
  intro t
  exact (halfBranch_iff q _).mpr (closed_of_open
    (capSmall_open hs (jrEM_uniform_bound hu hem t)))

end Weyl
end SeedCore.V5.CPTest

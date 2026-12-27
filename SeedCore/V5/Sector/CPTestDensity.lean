import SeedCore.V5.Sector.CPTestCounter

/-!
# Kiedy parzystość wymusza ortogonalność kolorów?

W węźle stałym inwersji przeciwne wartości własne β wystarczają. Na orbicie
dwuelementowej można przypisać dowolne spinory w pierwszym węźle. Wynik
odróżnia torusy z bokami długości 1 lub 2 od pozostałych.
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

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- C jest inwolucją. Może mieć także spinory własne, których iloczyn
mieszany nie znika. -/
def coincident : DiracSpinor := ((1,0),(0,1))

theorem coincident_overlap : diracInner (chargeConj coincident) coincident = -2 := by
  norm_num [C_overlap,coincident,canonicalWedge]

theorem coincident_neutral : diracDensity coincident = 2 := by
  norm_num [coincident,diracDensity,normSq]

variable [∀ a, NeZero (n a)]

theorem C_density_failure (hu : normSq u = 1) {q : ℝ} (hq : q ≠ 0) (A E : LinkArray n) :
    let D : DiracField n := fun _ => coincident
    (∀ x, diracDensity (C D x) = diracDensity (D x)) ∧
    ¬densityAligned u (join u (C D) D) ∧
    ¬gaussLaw q 0 (embed u q A) (axisLinks u E) (constantHiggs u) 0 (join u (C D) D) := by
  intro D
  have hn : ¬densityAligned u (join u (C D) D) := by
    intro h
    have hh := (densityAligned_iff hu _ _).mp h 0
    exact (by norm_num : (-2 : ℂ) ≠ 0) (coincident_overlap.symm.trans hh)
  refine ⟨C_density D,hn,?_⟩
  rw [C_gaussLaw_iff hu hq]
  exact fun h => hn ((C_densityAligned_iff hu D).mpr h.2)

theorem parity_density_odd (s : State2 n) (h : parityAxis s = s) (x : Sites n) :
    diracInner (s.1.2 x) (s.1.1 x) =
      -diracInner (s.1.2 (paritySite x)) (s.1.1 (paritySite x)) := by
  have hd : -paritySpinor s.1.1 = s.1.1 := congrArg (fun z => z.1.1) h
  have hp : paritySpinor s.1.2 = s.1.2 := congrArg (fun z => z.1.2) h
  rw [← congrFun hd x, ← congrFun hp x, Pi.neg_apply, inner_neg_right]
  simp only [paritySpinor,diracInner,add_comm]

theorem parity_density_at_fixed (s : State2 n) (h : parityAxis s = s) (x : Sites n)
    (hx : paritySite x = x) : diracInner (s.1.2 x) (s.1.1 x) = 0 := by
  have hh := parity_density_odd s h x
  rw [hx] at hh
  have he := eq_neg_iff_add_eq_zero.mp hh
  rw [← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem involution_short (h : ∀ a, n a ≤ 2) (x : Sites n) : paritySite x = x := by
  funext i
  change -x i = x i
  by_cases hx : x i = 0
  · rw [hx,neg_zero]
  · have hi := h i
    have hp := NeZero.pos (n i)
    have hne : (x i).val ≠ 0 := by
      intro he
      exact hx (Fin.ext he)
    have h₂ : n i = 2 := by have := (x i).isLt; omega
    have he : x i + x i = 0 :=
      ((period_two _).mpr ⟨by rw [h₂]; exact ⟨1,rfl⟩,by have := (x i).isLt; omega⟩).2
    exact (eq_neg_of_add_eq_zero_left he).symm

theorem involution_long (i : Fin 3) (h : 2 < n i) :
    paritySite (after i (0 : Sites n)) ≠ after i (0 : Sites n) := by
  intro he
  have hi : -(1 : Fin (n i)) = 1 := by simpa [paritySite,after] using congrFun he i
  have h₁ : (1 : Fin (n i)).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have hs : (1 : Fin (n i)) + 1 = 0 := by
    calc
      _ = -(1 : Fin (n i)) + 1 := congrArg (· + 1) hi.symm
      _ = 0 := neg_add_cancel _
  have hv := congrArg Fin.val hs
  rw [Fin.val_add,h₁,Fin.val_zero,Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Symetryzacja na orbicie dwuelementowej. -/
def orbitSpin (y : Sites n) (v : DiracSpinor) (x : Sites n) : DiracSpinor :=
  if x = y then v else 0

def parityPair (y : Sites n) (v : DiracSpinor) : State2 n :=
  let X := orbitSpin y v
  ((X - paritySpinor X,X + paritySpinor X),0,0)

theorem parityPair_fixed (y : Sites n) (v : DiracSpinor) :
    parityAxis (parityPair y v) = parityPair y v := by
  have h₀ : parityLinks (0 : LinkArray n) = 0 := by funext a x; simp [parityLinks]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext h₀ h₀)
  · funext x
    apply Prod.ext <;>
      simp [parityAxis,axisTurn,spatial,parityPair,paritySpinor,paritySite_involutive]
  · funext x
    apply Prod.ext <;>
      simp [parityAxis,axisTurn,spatial,parityPair,paritySpinor,paritySite_involutive,add_comm]

theorem parity_density_iff (hu : normSq u = 1) :
    (∀ s : State2 n, parityAxis s = s → densityAligned u (join u s.1.2 s.1.1)) ↔
      ∀ a, n a ≤ 2 := by
  constructor
  · intro h a
    by_contra! hlong
    let y := after a (0 : Sites n)
    have hy : paritySite y ≠ y := involution_long a hlong
    have he := (densityAligned_iff hu _ _).mp (h _ (parityPair_fixed y coincident)) y
    have hd : (parityPair y coincident).1.1 y = coincident := by
      simp [parityPair,paritySpinor,orbitSpin,hy]
    have hp : (parityPair y coincident).1.2 y = coincident := by
      simp [parityPair,paritySpinor,orbitSpin,hy]
    rw [hd,hp,diracInner_self,coincident_neutral] at he
    norm_num at he
  · intro h s hs
    exact (densityAligned_iff hu _ _).mpr fun x =>
      parity_density_at_fixed s hs x (involution_short h x)

end SeedCore.V5.CPTest

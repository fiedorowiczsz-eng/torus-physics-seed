import SeedCore.V5.Witness.PairNSolution

/-!
# Niezmienniczość translacyjna wzdłuż warstwy

Na poziomie L5 równania zachowują dowolny ustalony okres przesunięcia.
Dowód korzysta z dokładnej dynamiki dwugatunkowej v4 i jej jednoznaczności.
Wyodrębniamy kierunek 2 potrzebny do lokalnego testu neutralności.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.PairN

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiracMaxwellTwoSpecies

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r q : ℝ}

def shiftSpin (i : Fin 3) (X : DiracField n) : DiracField n := fun x => X (before i x)

def shiftLink (i : Fin 3) (B : LinkArray n) : LinkArray n := fun a x => B a (before i x)

theorem shift_after (i a : Fin 3) (x : Sites n) :
    before i (after a x) = after a (before i x) := by
  apply (translation a).symm.injective
  change before a (before i (after a x)) = before a (after a (before i x))
  rw [before_comm i a, before_after, before_after]

theorem shift_dirac (i : Fin 3) (m r q : ℝ) (B : LinkArray n) (X : DiracField n) (x : Sites n) :
    diracWilsonH m r q (shiftLink i B) (shiftSpin i X) x =
      diracWilsonH m r q B X (before i x) := by
  simp only [diracWilsonH, shiftLink, shiftSpin, massWilsonOp, wilsonLap, weylKin, covDiff,
    gridLink, shift_after, before_comm]

theorem shift_current (i : Fin 3) (r q : ℝ) (B : LinkArray n) (X : DiracField n)
    (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r q (shiftLink i B) (shiftSpin i X) a x =
      diracWilsonCurrent r q B X a (before i x) := by
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    shiftLink, shiftSpin, gridLink, shift_after]

theorem shift_magnetic (i : Fin 3) (B : LinkArray n) (a : Fin 3) (x : Sites n) :
    magnetic (shiftLink i B) a x = magnetic B a (before i x) := by
  simp only [magnetic, coDiv, diff, flux, shiftLink, shift_after, before_comm]

variable {P D P' D' : ℝ → DiracField n} {A E A' E' : ℝ → LinkArray n}

theorem shift_dynamics (i : Fin 3) (h : DiracMaxwellTwoSpecies m r q D P A E) :
    DiracMaxwellTwoSpecies m r q (fun t => shiftSpin i (D t)) (fun t => shiftSpin i (P t))
      (fun t => shiftLink i (A t)) (fun t => shiftLink i (E t)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t x
    rw [shift_dirac]
    exact h.1 t (before i x)
  · intro t x
    rw [shift_dirac]
    exact h.2.1 t (before i x)
  · exact fun t a x => h.2.2.1 t a (before i x)
  · intro t a x
    rw [shift_magnetic, twoSpeciesCurrent, shift_current, shift_current]
    exact h.2.2.2 t a (before i x)

theorem two_unique (h : DiracMaxwellTwoSpecies m r q D P A E)
    (h' : DiracMaxwellTwoSpecies m r q D' P' A' E')
    (hd : D' 0 = D 0) (hp : P' 0 = P 0) (ha : A' 0 = A 0) (he : E' 0 = E 0) :
    ∀ t, D' t = D t ∧ P' t = P t ∧ A' t = A t ∧ E' t = E t := by
  have heq : (fun t => ((D' t, P' t), A' t, E' t)) = fun t => ((D t, P t), A t, E t) :=
    (twoSpecies_global_well_posed m r q (D 0) (P 0) (A 0) (E 0)).unique
      ⟨by simp only [hd,hp,ha,he],h'⟩ ⟨rfl,h⟩
  intro t
  simpa only [Prod.mk.injEq, and_assoc] using congrFun heq t

def Along {α : Type} (f : Sites n → α) : Prop := ∀ x, f (before 2 x) = f x

def AlongLinks (B : LinkArray n) : Prop := ∀ a, Along (B a)

theorem Along.next {α : Type} {f : Sites n → α} (hf : Along f) (x : Sites n) :
    f (after 2 x) = f x := by simpa only [before_after] using (hf (after 2 x)).symm

theorem along_time (h : DiracMaxwellTwoSpecies m r q D P A E)
    (hd : Along (D 0)) (hp : Along (P 0)) (ha : AlongLinks (A 0)) (he : AlongLinks (E 0))
    (t : ℝ) : Along (D t) ∧ Along (P t) ∧ AlongLinks (A t) ∧ AlongLinks (E t) := by
  obtain ⟨hd',hp',ha',he'⟩ := two_unique h (shift_dynamics 2 h)
    (funext hd) (funext hp) (funext fun a => funext (ha a)) (funext fun a => funext (he a)) t
  exact ⟨congrFun hd',congrFun hp',fun a => congrFun (congrFun ha' a),
    fun a => congrFun (congrFun he' a)⟩

end SeedCore.V5.PairN

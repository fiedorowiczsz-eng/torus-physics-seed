import SeedCore.V5.Witness.PairNTranslation

/-!
# Dokładne powielenie płaskich warstw

Zwijamy okresy 1 i 2 do jednego węzła, zachowując obie pętle i ich
potencjały. Odwzorowanie węzłów komutuje z każdym krokiem po kracie.
Dlatego po odtworzeniu pól na całym torusie nadal obowiązują równania
dwóch gatunków z pełnym sprzężeniem zwrotnym i tą samą wartością q.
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

def strip (n : Fin 3 → ℕ) (i : Fin 3) : ℕ := if i = 0 then n 0 else 1

instance strip_period (n : Fin 3 → ℕ) [∀ a, NeZero (n a)] (i : Fin 3) : NeZero (strip n i) := by
  constructor
  unfold strip
  split
  · exact NeZero.ne _
  · exact one_ne_zero

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def collapse (x : Sites n) : Sites (strip n)
  | 0 => x 0
  | 1 => 0
  | 2 => 0

theorem collapse_after (a : Fin 3) (x : Sites n) :
    collapse (after a x) = after a (collapse x) := by
  funext i
  fin_cases i
  · by_cases ha : a = 0
    · subst a
      simp [collapse, after]
      rfl
    · simp [collapse, after, Ne.symm ha]
      rfl
  · exact Subsingleton.elim (α := Fin 1) _ _
  · exact Subsingleton.elim (α := Fin 1) _ _

theorem collapse_before (a : Fin 3) (x : Sites n) :
    collapse (before a x) = before a (collapse x) := by
  apply (translation a).injective
  change after a (collapse (before a x)) = after a (before a (collapse x))
  rw [← collapse_after, after_before, after_before]

def repeatSpin (X : DiracField (strip n)) : DiracField n := fun x => X (collapse x)
def repeatLinks (B : LinkArray (strip n)) : LinkArray n := fun a x => B a (collapse x)

theorem repeat_flux (B : LinkArray (strip n)) (a b : Fin 3) (x : Sites n) :
    flux (repeatLinks B) a b x = flux B a b (collapse x) := by
  simp only [flux, repeatLinks, collapse_after]

theorem repeat_dirac (m r q : ℝ) (B : LinkArray (strip n)) (X : DiracField (strip n))
    (x : Sites n) :
    diracWilsonH m r q (repeatLinks B) (repeatSpin X) x =
      diracWilsonH m r q B X (collapse x) := by
  simp only [diracWilsonH, repeatLinks, repeatSpin, massWilsonOp, wilsonLap, weylKin,
    covDiff, gridLink, collapse_after, collapse_before]

theorem repeat_current (r q : ℝ) (B : LinkArray (strip n)) (X : DiracField (strip n))
    (a : Fin 3) (x : Sites n) :
    diracWilsonCurrent r q (repeatLinks B) (repeatSpin X) a x =
      diracWilsonCurrent r q B X a (collapse x) := by
  simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
    repeatLinks, repeatSpin, gridLink, collapse_after]

theorem repeat_magnetic (B : LinkArray (strip n)) (a : Fin 3) (x : Sites n) :
    magnetic (repeatLinks B) a x = magnetic B a (collapse x) := by
  simp only [magnetic, coDiv, diff, repeat_flux, collapse_before]

variable {m r q : ℝ} {u : SeedPair}
variable {X Y : ℝ → DiracField (strip n)} {B F : ℝ → LinkArray (strip n)}

theorem repeat_dynamics (h : DiracMaxwellTwoSpecies m r q Y X B F) :
    DiracMaxwellTwoSpecies m r q (fun t => repeatSpin (Y t)) (fun t => repeatSpin (X t))
      (fun t => repeatLinks (B t)) (fun t => repeatLinks (F t)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t x
    rw [repeat_dirac]
    exact h.1 t (collapse x)
  · intro t x
    rw [repeat_dirac]
    exact h.2.1 t (collapse x)
  · exact fun t a x => h.2.2.1 t a (collapse x)
  · intro t a x
    rw [repeat_magnetic, twoSpeciesCurrent, repeat_current, repeat_current]
    exact h.2.2.2 t a (collapse x)

theorem repeated_solution {P D : ℝ → DiracField n} {A E : ℝ → LinkArray n}
    (h : Solution u q 0 P D A E) (h' : Solution u q 0 X Y B F) (t : ℝ) :
    repeatSpin (Y t) = D t ∧ repeatSpin (X t) = P t ∧
      repeatLinks (B t) = A t ∧ repeatLinks (F t) = E t := by
  refine two_unique h.two (repeat_dynamics h'.two) ?_ ?_ ?_ ?_ t
  · rw [h'.initD, h.initD]; rfl
  · rw [h'.initP, h.initP]; rfl
  · rw [h'.initA, h.initA]; rfl
  · rw [h'.initE, h.initE]; rfl

end SeedCore.V5.PairN

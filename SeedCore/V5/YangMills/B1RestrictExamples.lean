import SeedCore.V5.YangMills.B1RestrictLift
import SeedCore.V5.YangMills.B1RestrictWitness
import SeedCore.V5.YangMills.B1RestrictNeutral

/-!
# Niezależność testów na globalnych trajektoriach L5

Każdy przykład na skończonym torusie ma pełny więz Gaussa w chwili
początkowej przy zerowym tle. W przykładzie dodatnim zachowany jest również
ten więz przez cały czas, przy ściśle dodatniej gęstości fermionów.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.B1Restrict

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L4_DiracWilsonConservation
open SeedCore.L4_DiracWilsonWellPosed (State)
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi SeedCore.L5_GeorgiGlashowSpectrum
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction
open SeedCore.L5_JRCurrent SeedCore.L5_EmbeddedJRMaxwell
open Matrix


variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {q gY : ℝ}

/-- Ścisłe wspólne rozwiązanie cząstek obu znaków bez tła. -/
theorem neutral_exact (hq : q ≠ 0) (lam m r : ℝ) :
    embeddedJRMaxwell (n := n) pole m r 0 q (neutralRest m) 0 0 ∧
    axisCanonical (n := n) pole lam 1 m r 0 q (neutralRest m) 0 0 ∧
    (∀ t, gaussLaw (n := n) q 0 (embed pole q 0) (axisLinks pole 0)
      (constantHiggs pole) 0 (neutralRest m t)) ∧
    ∀ t (x : Sites n), jrDensity (neutralRest m t x) = 4 := by
  have hd := neutral_solution (n := n) m r q
  refine ⟨hd,(lift_iff pole_unit hq hd).mpr ⟨?_,?_,?_⟩,neutral_gauss m q,neutral_density m⟩
  · intro t
    funext a b x
    exact flux_zero a b x
  · intro t a x K hK
    rw [neutral_current m r q t hK, neutral_current m r q t (axis_alg pole), mul_zero]
  · intro t
    exact (scalarBalanced_zero pole_unit lam 1 _).mpr (Or.inr (one_pow _))

/-- Dane z neutralnym izospinem, z których wyrasta trajektoria L5.
Dwa możliwe rodzaje defektu wystarczają do wykluczenia pełnej trajektorii
z identyczną ewolucją pól, bez założenia istnienia takiej trajektorii. -/
theorem no_axis_example (hq : q ≠ 0) (lam v m r gY : ℝ) (P : IsoSpinor)
    (hp : ∀ K, IsSu2Alg K → colourDensity K P = 0)
    (hbad : ¬(currentAligned (n := n) pole r (embed pole q 0) (fun _ => P) ∧
      scalarBalanced (n := n) pole lam v gY (fun _ => P))) :
    ∃ s : ℝ → JRState n, s 0 = ((fun _ => P),0,0) ∧ follows pole m r gY q s ∧
      (∀ t, jrGauss pole q 0 (s t) = 0) ∧
      gaussLaw q 0 (embed pole q (s 0).2.1) (axisLinks pole (s 0).2.2)
        (constantHiggs pole) 0 (s 0).1 ∧
      ¬axisCanonical pole lam v m r gY q (fun t => (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) := by
  have hg := axial_initial (n := n) pole q (fun _ => P) (fun _ => hp _ (axis_alg pole))
  obtain ⟨s,⟨hs,hd,hg',_⟩,_⟩ := embeddedJRMaxwell_Cauchy pole_unit m r gY q 0 _ hg
  refine ⟨s,hs,hd,hg',?_,?_⟩
  · rw [hs]
    exact neutral_initial pole q _ (fun _ => hp)
  · intro h
    obtain ⟨_,hj,hφ⟩ := (lift_iff pole_unit hq hd).mp h
    apply hbad
    simpa only [hs] using And.intro (hj 0) (hφ 0)

/-- Zbilansowany Higgs w chwili początkowej, niezbilansowany prąd. -/
theorem crossed_global (hq : q ≠ 0) (lam m r gY : ℝ) :
    ∃ s : ℝ → JRState n, s 0 = ((fun _ => crossed),0,0) ∧ follows pole m r gY q s ∧
      (∀ t, jrGauss pole q 0 (s t) = 0) ∧
      gaussLaw q 0 (embed pole q (s 0).2.1) (axisLinks pole (s 0).2.2)
        (constantHiggs pole) 0 (s 0).1 ∧
      ¬axisCanonical pole lam 1 m r gY q (fun t => (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) :=
  no_axis_example hq lam 1 m r gY crossed (fun _ hK => crossed_density hK)
    (fun h => (crossed_obstruction lam r gY q).2.2 h.1)

/-- Prąd na osi w chwili początkowej, niezbilansowany Higgs. -/
theorem twisted_global (hq : q ≠ 0) (hg : gY ≠ 0) (lam v m r : ℝ) :
    ∃ s : ℝ → JRState n, s 0 = ((fun _ => twisted),0,0) ∧ follows pole m r gY q s ∧
      (∀ t, jrGauss pole q 0 (s t) = 0) ∧
      gaussLaw q 0 (embed pole q (s 0).2.1) (axisLinks pole (s 0).2.2)
        (constantHiggs pole) 0 (s 0).1 ∧
      ¬axisCanonical pole lam v m r gY q (fun t => (s t).1)
        (fun t => (s t).2.1) (fun t => (s t).2.2) :=
  no_axis_example hq lam v m r gY twisted (fun _ hK => twisted_density hK)
    (fun h => (twisted_obstruction hg lam v r q).2.2 h.2)

end SeedCore.V5.B1Restrict

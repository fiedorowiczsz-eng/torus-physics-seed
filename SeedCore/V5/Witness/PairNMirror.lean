import SeedCore.V5.Witness.PairNTranslation

/-!
# Odbicie kierunku 2 połączone z zamianą ładunków

Na polach stałych wzdłuż tej osi odbicie przestrzenne redukuje się do
jawnego działania na spinach i znakach składowych łączy. W równaniu
Weyla znak pochodzi z antykomutacji macierzy Pauliego w kierunkach
0 i 1 oraz z odwrócenia różnicy kowariantnej w kierunku 2.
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

variable {n : Fin 3 → ℕ}

def reflectLinks (A : LinkArray n) : LinkArray n :=
  fun i x => if i = 2 then A i x else -A i x

def reflectSpin (X : DiracField n) : DiracField n :=
  fun x => (pauli 2 (X x).2, pauli 2 (X x).1)

theorem reflect_involutive (X : DiracField n) : reflectSpin (reflectSpin X) = X := by
  funext x
  simp [reflectSpin, pauli_sq]

theorem reflect_density (X : DiracField n) (x : Sites n) :
    diracDensity (reflectSpin X x) = diracDensity (X x) := by
  simp [reflectSpin, diracDensity, pauli, linearStep, normSq, add_comm]

theorem pauli_sum (f : Fin 3 → SeedPair) :
    pauli 2 (∑ i, f i) = ∑ i, pauli 2 (f i) := by
  simp only [Fin.sum_univ_three, pauli_add]

variable [∀ a, NeZero (n a)] {A : LinkArray n} {X : DiracField n}

theorem reflected_difference (q : ℝ) (ha : AlongLinks A) {f : Sites n → SeedPair}
    (hf : Along f) (i : Fin 3) (x : Sites n) :
    pauli i (covDiff q (reflectLinks A) i (fun y => pauli 2 (f y)) x) =
      -pauli 2 (pauli i (covDiff (-q) A i f x)) := by
  by_cases hi : i = 2
  · subst i
    have hc : covDiff q (reflectLinks A) 2 (fun y => pauli 2 (f y)) x =
        -pauli 2 (covDiff (-q) A 2 f x) := by
      simp only [covDiff, gridLink, reflectLinks, ite_true, ha 2 x, hf x, hf.next x,
        neg_mul, phase_neg, star_star, pauli_smul, pauli_sub, ← smul_neg, neg_sub]
    rw [hc, pauli_neg]
  · have hc : covDiff q (reflectLinks A) i (fun y => pauli 2 (f y)) x =
        pauli 2 (covDiff (-q) A i f x) := by
      simp only [covDiff, gridLink, reflectLinks, ite_eq_right hi, mul_neg, neg_mul,
        pauli_smul, pauli_sub]
    rw [hc]
    exact eq_neg_of_add_eq_zero_left (pauli_anticomm hi _)

theorem reflected_weyl (s q : ℝ) (ha : AlongLinks A) {f : Sites n → SeedPair}
    (hf : Along f) (x : Sites n) :
    weylKin s q (reflectLinks A) (fun y => pauli 2 (f y)) x =
      pauli 2 (weylKin (-s) (-q) A f x) := by
  rw [weylKin, weylKin, pauli_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflected_difference q ha hf, pauli_smul, smul_neg, ← neg_smul]
  congr 1
  push_cast
  ring

theorem reflected_dirac (q : ℝ) (ha : AlongLinks A) (hx : Along X) (x : Sites n) :
    diracWilsonH 0 0 q (reflectLinks A) (reflectSpin X) x =
      reflectSpin (diracWilsonH 0 0 (-q) A X) x := by
  have hl : Along (fun y => (X y).1) := fun y => congrArg Prod.fst (hx y)
  have hr : Along (fun y => (X y).2) := fun y => congrArg Prod.snd (hx y)
  simp only [diracWilsonH, reflectSpin, massWilsonOp, Complex.ofReal_zero,
    zero_div, zero_smul, add_zero, reflected_weyl 1 q ha hr,
    reflected_weyl (-1) q ha hl, neg_neg]

theorem reflected_pair {i : Fin 3} (hi : i ≠ 2) (z : ℂ) (p d : SeedPair) :
    pairInner (pauli 2 p) (pauli i (z • pauli 2 d)) =
      -pairInner p (pauli i (z • d)) := by
  rw [← pauli_smul, eq_neg_of_add_eq_zero_left (pauli_anticomm hi (z • d)),
    ← pauli_neg, ← pauli_hermitian, pauli_sq]
  simpa only [neg_one_smul, neg_mul, one_mul] using
    pairInner_smul_right (-1) p (pauli i (z • d))

theorem reflected_axis (z : ℂ) (p : SeedPair) :
    (pairInner (pauli 2 p) (pauli 2 (star z • pauli 2 p))).re =
      (pairInner p (pauli 2 (z • p))).re := by
  rw [← pauli_smul, ← pauli_hermitian, pauli_sq]
  have hc : star (pairInner p (pauli 2 (star z • p))) = pairInner p (pauli 2 (z • p)) := by
    rw [pairInner_conj, pauli_hermitian, pauli_smul, pairInner_smul_left,
      pairInner_smul_right, star_star]
  rw [← hc]
  exact (Complex.conj_re _).symm

theorem reflected_current (q : ℝ) (A : LinkArray n) (hx : Along X) (i : Fin 3) (x : Sites n) :
    diracWilsonCurrent 0 q (reflectLinks A) (reflectSpin X) i x =
      -reflectLinks (diracWilsonCurrent 0 (-q) A X) i x := by
  by_cases hi : i = 2
  · subst i
    simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
      zero_mul, add_zero, reflectLinks, ite_true, gridLink, neg_mul, phase_neg, star_star,
      reflectSpin, hx.next x, reflected_axis]
    ring
  · simp only [diracWilsonCurrent, diracCurrent, chiralLinkCurrent, wilsonLinkCurrent,
      zero_mul, add_zero, reflectLinks, ite_eq_right hi, gridLink, neg_mul, mul_neg,
      reflectSpin, reflected_pair hi, Complex.neg_re]
    ring

end SeedCore.V5.PairN

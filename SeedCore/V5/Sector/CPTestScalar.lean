import SeedCore.V5.Sector.CPTestFlow
import SeedCore.V5.Sector.CPTestAlignment

/-!
# C w porównawczym skalarnym operatorze Yukawy

Stały jednostkowy Higgs daje masy m+g i m−g. Na każdej niezerowej gałęzi
zachowanie relacji C wymaga równości samych mas, a nie tylko ich modułów.
Posługujemy się operatorem scalarYukawaH z SEED przy pełnym członie Wilsona.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {u : SeedPair}

omit [∀ a, NeZero (n a)] in
theorem C_beta (v : DiracSpinor) : betaSpin (chargeConj v) = -chargeConj (betaSpin v) := by
  simp [betaSpin,chargeConj]

omit [∀ a, NeZero (n a)] in
theorem C_beta_overlap (v : DiracSpinor) :
    diracInner (chargeConj v) (betaSpin v) = 0 := by
  simp only [diracInner,chargeConj,betaSpin,pairInner,kramersAntipode,Prod.fst_neg,
    Prod.snd_neg,star_neg,star_star]
  ring

omit [∀ a, NeZero (n a)] in
theorem C_beta_expectation (v : DiracSpinor) :
    (diracInner (chargeConj v) (betaSpin (chargeConj v))).re =
      -(diracInner v (betaSpin v)).re := by
  rw [C_beta,inner_neg_right,C_inner,Complex.neg_re,Complex.star_def,Complex.conj_re]

theorem same_mass (a b r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonH a r q A D = diracWilsonH b r q A D ↔ a = b ∨ D = 0 := by
  constructor
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    have hz {v : SeedPair} (he : (a : ℂ) • v = (b : ℂ) • v) : v = 0 := by
      rw [← sub_eq_zero,← sub_smul] at he
      exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hab))
    right
    funext x
    have hl := congrArg Prod.fst (congrFun h x)
    have hr := congrArg Prod.snd (congrFun h x)
    simp only [diracWilsonH,massWilsonOp] at hl hr
    exact Prod.ext (hz (add_right_cancel (add_left_cancel hr)))
      (hz (add_right_cancel (add_left_cancel hl)))
  · rintro (rfl|rfl)
    · rfl
    · rw [dw_zero_input,dw_zero_input]

theorem C_mass_iff (a b r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonH a r (-q) A (C D) = -C (diracWilsonH b r q A D) ↔ a = b ∨ D = 0 := by
  rw [C_Hamiltonian,neg_inj]
  have hi : Function.Injective (C (n := n)) := by
    intro X Y he
    simpa only [C_twice] using congrArg C he
  rw [hi.eq_iff,same_mass]

theorem C_scalar_no_pair (hu : normSq u = 1) {m r q g : ℝ} (hg : g ≠ 0)
    {A : ℝ → LinkArray n} {P D : ℝ → DiracField n}
    (hd : ∀ t x, IsoDeriv (fun s => join u (P s) (D s) x)
      ((-Complex.I) • scalarYukawaH m r g (embed u q (A t))
        (fun _ => blochHiggs u) (join u (P t) (D t)) x) t)
    (hp : ∀ t, P t = C (D t)) (t : ℝ) :
    P t = 0 ∧ D t = 0 := by
  simp only [scalarYukawaH_join hu] at hd
  simp only [join,mix_smul,IsoDeriv.mix_iff hu] at hd
  have hP : SpinSol (m + g) r (-q) A P :=
    fun s => hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (hd s x).1
  have hD : SpinSol (m - g) r q A D :=
    fun s => hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (hd s x).2
  rw [funext hp] at hP
  have he := (hP t).unique (C_spinSol hD t)
  have hc := smul_right_injective (DiracField n) (neg_ne_zero.mpr Complex.I_ne_zero) he
  have hz : C (D t) = 0 :=
    ((same_mass _ _ _ _ _ _).mp hc).resolve_left (fun h => hg (by linarith))
  refine ⟨(hp t).trans hz,?_⟩
  rw [← C_twice (D t),hz]
  funext x
  simp [C,chargeConj,kramersAntipode]

end SeedCore.V5.CPTest

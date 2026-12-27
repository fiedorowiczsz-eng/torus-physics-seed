import SeedCore.V5.Sector.CPTestFlow
import SeedCore.V5.Sector.CPTestAlignment
import SeedCore.V5.Sector.CPTestDensity
import SeedCore.V5.YangMills.B1RestrictSources
import SeedCore.V5.YangMills.B1RestrictNoGo

/-!
# Zakres symetrii C dla chiralnego źródła Jackiwa–Rebbiego

C odwraca operator H wraz z członem chiralnym przy tej samej wartości g.
W osiowym dublecie JR wartości g na gałęziach są jednak przeciwne.
Przy gY ≠ 0 i stałym jednostkowym Higgsie trwała relacja P = C D
wymusza zatem całkowity zanik dubletu.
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

theorem C_chiral (m r g q : ℝ) (A : LinkArray n) (D : DiracField n) :
    chiralDW m r g (-q) A (C D) = -C (chiralDW m r g q A D) := by
  funext x
  rw [chiralDW,C_Hamiltonian]
  simp only [chiralDW,Pi.neg_apply,C,C_add,C_smul,C_axial,
    show star (g : ℂ) = g by simp,smul_neg]
  abel

theorem C_chiral_iff (m r q : ℝ) {g : ℝ} (hg : g ≠ 0)
    (A : LinkArray n) (D : DiracField n) :
    chiralDW m r g (-q) A (C D) = -C (chiralDW m r (-g) q A D) ↔ D = 0 := by
  rw [← C_chiral]
  constructor
  · intro h
    funext x
    have hh := congrFun h x
    rw [chiralDW, chiralDW, Complex.ofReal_neg, neg_smul] at hh
    have hz : (g : ℂ) • axial (C D x) = 0 := by
      have hsum := eq_neg_iff_add_eq_zero.mp (add_left_cancel hh)
      rw [← two_smul ℂ] at hsum
      exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
    have hc : axial (C D x) = 0 :=
      (smul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hg)
    have ha (v : DiracSpinor) : axial (axial v) = v := by
      simp only [axial, smul_smul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have h₀ : C D x = 0 := by rw [← ha (C D x), hc]; simp [axial]
    change D x = 0
    rw [← chargeConj_involutive (D x), ← show C D x = chargeConj (D x) from rfl, h₀]
    simp [chargeConj, kramersAntipode]
  · rintro rfl
    have hz : C (0 : DiracField n) = 0 := by funext x; simp [C,chargeConj,kramersAntipode]
    rw [hz,chiralDW_zero_input,chiralDW_zero_input]

theorem C_chiral_no_pair (hu : normSq u = 1) {m r q g : ℝ} (hg : g ≠ 0)
    {A : ℝ → LinkArray n} {P D : ℝ → DiracField n}
    (hd : jrEvolution m r g (fun t => embed u q (A t)) (fun _ _ => blochHiggs u)
      (fun t => join u (P t) (D t)))
    (hp : ∀ t, P t = C (D t)) (t : ℝ) :
    P t = 0 ∧ D t = 0 := by
  obtain ⟨h₁,h₂⟩ := (jrEvolution_iff hu m r g q A P D).mp hd
  have hP : HasDerivAt P ((-Complex.I) • chiralDW m r g (-q) (A t) (P t)) t :=
    hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (h₁ t x)
  have hD : HasDerivAt D ((-Complex.I) • chiralDW m r (-g) q (A t) (D t)) t :=
    hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (h₂ t x)
  rw [funext hp] at hP
  have he := hP.unique (C_deriv hD)
  have hc (X : DiracField n) : C ((-Complex.I) • X) = (-Complex.I) • (-C X) := by
    funext x
    simp only [C,Pi.smul_apply,Pi.neg_apply,C_smul]
    simp
  rw [hc] at he
  have hz := (C_chiral_iff m r q hg (A t) (D t)).mp
    (smul_right_injective (DiracField n) (neg_ne_zero.mpr Complex.I_ne_zero) he)
  refine ⟨?_,hz⟩
  rw [hp t,hz]
  funext x
  simp [C,chargeConj,kramersAntipode]

/-- Jeden zajęty węzeł. Wszystkie prądy mieszane znikają, także dla
niezerowego współczynnika Wilsona. Źródło Higgsa nie może być równoważone
w każdym węźle żadnym wspólnym doborem λ, v przy gY różnym od zera. -/
theorem C_Higgs_failure (hu : normSq u = 1) (hn : ∀ a, 1 < n a)
    {g q : ℝ} (hg : g ≠ 0) (hq : q ≠ 0) (r : ℝ) (A : LinkArray n) :
    let D : DiracField n := orbitSpin 0 axialSpin
    densityAligned u (join u (C D) D) ∧
    currentAligned u r (embed u q A) (join u (C D) D) ∧
    gaussLaw q 0 (embed u q A) (axisLinks u 0) (constantHiggs u) 0 (join u (C D) D) ∧
    ∀ lam v, ¬scalarBalanced u lam v g (join u (C D) D) := by
  intro D
  have hw (x : Sites n) : canonicalWedge (D x).1 (D x).2 = 0 := by
    by_cases h : x = 0 <;> simp [D,orbitSpin,h,axialSpin,canonicalWedge]
  refine ⟨(C_densityAligned_iff hu _).mpr hw,?_,
    (C_gaussLaw_iff hu hq A 0 D).mpr ⟨by funext x; simp [divergence,diff],hw⟩,?_⟩
  · rw [C_currentAligned_iff hu]
    intro a x
    by_cases h : x = 0
    · subst x
      have hp : pauli a 0 = 0 := by simpa only [sub_self] using pauli_sub a 0 0
      simp [D,orbitSpin,after_ne_origin (hn a),mixedCoeff,diracInner,pairInner,hop,hp]
    · have hzero : C D x = 0 := by simp [C,D,orbitSpin,h,chargeConj,kramersAntipode]
      simp [hzero,mixedCoeff,diracInner,pairInner]
  · intro lam v hs
    have hh := (C_scalarBalanced_iff hu _ _ _ _).mp hs
    have h₀ := hh 0
    have h₁ := hh (after 0 0)
    simp only [D,orbitSpin,ite_true,axialSpin_expectation] at h₀
    have hz : 4 * lam * (1 - v ^ 2) = 0 := h₁.trans (by
      simp [D,orbitSpin,after_ne_origin (hn 0),diracInner,pairInner])
    exact hg (by linarith)

end SeedCore.V5.CPTest

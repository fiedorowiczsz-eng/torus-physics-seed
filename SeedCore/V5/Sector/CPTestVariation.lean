import SeedCore.V5.Sector.CPTestSwap

/-!
# Niezależny test znaku przez wariację energii

Jeżeli jedno przekształcenie S spinorów, niezależne od A, zachowuje
rzeczywisty iloczyn i przeplata H(q,A) z −H(−q,A), suma energii pary
znika dla każdego A. Zmiana pojedynczego łącza daje zerowe źródło.
Dopuszczamy również dowolny wybór wspólnej fazy operatora C.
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


open SeedCore.L5_DiscreteIntegrator (diracWilsonH_smul)

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {m r q : ℝ}

theorem source_of_constant_energy {P D : DiracField n} {b : ℝ}
    (h : ∀ A : LinkArray n, matterEnergy m r (-q) A P + matterEnergy m r q A D = b)
    (A : LinkArray n) : q • twoSpeciesCurrent r q A D P = 0 := by
  funext a x
  have hd := jrEnergy_variation_twoSpecies pole_unit m r 0 q A
    (fun _ => blochHiggs pole) P D a x
  simp only [jrEnergy_join pole_unit,h,zero_mul,add_zero] at hd
  exact neg_eq_zero.mp (hd.unique (hasDerivAt_const _ _))

def realInner (D X : DiracField n) : ℝ := ∑ x, (diracInner (D x) (X x)).re

/-- S może nawet mieszać węzły. Wystarczą dwie tożsamości operatorowe
na wszystkich polach, bez wybierania reprezentacji macierzy Diraca. -/
theorem source_of_reversal (S : DiracField n → DiracField n)
    (hs : ∀ D X, realInner (S D) (S X) = realInner D X)
    (hh : ∀ A D, diracWilsonH m r (-q) A (S D) = -S (diracWilsonH m r q A D))
    (D : DiracField n) (A : LinkArray n) : q • twoSpeciesCurrent r q A D (S D) = 0 := by
  apply source_of_constant_energy (m := m) (b := 0)
  intro B
  have he (X Y : DiracField n) : realInner X (-Y) = -realInner X Y := by
    simp only [realInner,Pi.neg_apply,inner_neg_right,Complex.neg_re,Finset.sum_neg_distrib]
  change realInner (S D) (diracWilsonH m r (-q) B (S D)) +
    realInner D (diracWilsonH m r q B D) = 0
  rw [hh,he,hs,neg_add_cancel]

theorem reversal_current (S : DiracField n → DiracField n)
    (hs : ∀ D X, realInner (S D) (S X) = realInner D X)
    (hh : ∀ A D, diracWilsonH m r (-q) A (S D) = -S (diracWilsonH m r q A D))
    (hq : q ≠ 0) (D : DiracField n) (A : LinkArray n) :
    diracWilsonCurrent r (-q) A (S D) = diracWilsonCurrent r q A D := by
  have he := (smul_eq_zero.mp (source_of_reversal S hs hh D A)).resolve_left hq
  funext a x
  exact (sub_eq_zero.mp (congrFun (congrFun he a) x)).symm

variable {z : ℂ}

theorem phase_coeff (hz : star z * z = 1) (r : ℝ) (D : DiracField n) (a : Fin 3) (x : Sites n) :
    linkCoeff r (z • D) a x = linkCoeff r D a x := by
  have he (p d : SeedPair) : pairInner (z • p) (z • d) = pairInner p d := by
    rw [pairInner_smul_left,pairInner_smul_right,← mul_assoc,hz,one_mul]
  simp only [linkCoeff,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,pauli_smul,he]

theorem phase_C_current (hz : star z * z = 1) (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonCurrent r (-q) A (z • C D) = diracWilsonCurrent r q A D := by
  rw [← C_current r q A D]
  funext a x
  apply neg_injective
  rw [← linkCoeff_current_identity,← linkCoeff_current_identity,phase_coeff hz]

variable {D P : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem phase_C_from_initial (h : DiracMaxwellTwoSpecies m r q D P A E)
    (h₀ : P 0 = z • C (D 0)) : ∀ t, P t = z • C (D t) := by
  obtain ⟨hd,hp⟩ := spinSol_of_twoSpecies h
  have hs : SpinSol m r (-q) A (fun t => z • C (D t)) := by
    intro t
    rw [diracWilsonH_smul,smul_comm (-Complex.I) z]
    exact (C_spinSol hd t).const_smul z
  exact congrFun (spinSol_unique hp hs h₀)

theorem phase_C_no_excitation (hz : star z * z = 1) (h : DiracMaxwellTwoSpecies m r q D P A E)
    (h₀ : P 0 = z • C (D 0)) (he : E 0 = 0) (hb : ∀ a b x, flux (A 0) a b x = 0) (t : ℝ) :
    E t = 0 ∧ A t = A 0 ∧ ∀ a b x, flux (A t) a b x = 0 := by
  have hv := free_fields (A := A) (E := E) h.2.2.1 (fun s a x => by
    simpa only [twoSpeciesCurrent,phase_C_from_initial h h₀ s,phase_C_current hz,
      sub_self,mul_zero,sub_zero] using h.2.2.2 s a x)
  exact C_no_excitation hv (by funext x; simp [C,chargeConj,kramersAntipode]; rfl) he hb t

end SeedCore.V5.CPTest

import SeedCore.L5_JRCurrent

/-!
# Sprzężenie ładunkowe klasycznego pola SEED

Na kracie P ma ładunek −q, D ma ładunek +q. Definiujemy P = C D przy
niezmienionym potencjale A. Oddzielamy prąd liczby, źródło pola i energię.
Wszystkie wzory są punktowe lub dokładnie zsumowane, bez granicy ciągłej.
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

variable {n : Fin 3 → ℕ} {u : SeedPair}

/-- Punktowe rozszerzenie rzeczywistej inwolucji L4 na całą kratę. -/
def C (D : DiracField n) : DiracField n := fun x => chargeConj (D x)

theorem C_twice (D : DiracField n) : C (C D) = D :=
  funext fun _ => chargeConj_involutive _

theorem C_density (D : DiracField n) (x : Sites n) :
    diracDensity (C D x) = diracDensity (D x) := chargeConj_density _

theorem C_inner (v w : DiracSpinor) :
    diracInner (chargeConj v) (chargeConj w) = star (diracInner v w) := by
  simp only [diracInner, chargeConj, kramersAntipode, pairInner, Prod.fst_neg,
    Prod.snd_neg, star_neg, star_star, star_add, star_mul]
  ring

theorem inner_neg_right (p d : DiracSpinor) : diracInner p (-d) = -diracInner p d := by
  simp only [diracInner, pairInner, Prod.fst_neg, Prod.snd_neg]
  ring

theorem C_smul (c : ℂ) (v : DiracSpinor) :
    chargeConj (c • v) = star c • chargeConj v := by
  apply Prod.ext <;> simp only [chargeConj, Prod.smul_fst, Prod.smul_snd, kramers_smul, smul_neg]

theorem C_add (v w : DiracSpinor) :
    chargeConj (v + w) = chargeConj v + chargeConj w := by
  apply Prod.ext <;> simp only [chargeConj, Prod.fst_add, Prod.snd_add, kramers_add, neg_add]

theorem C_hop (r s : ℝ) (a : Fin 3) (v : DiracSpinor) :
    hop r s a (chargeConj v) = -chargeConj (hop r s a v) := by
  apply Prod.ext <;>
    simp only [hop, chargeConj, Prod.fst_neg, Prod.snd_neg, kramers_sub, kramers_smul,
      pauli_neg, pauli_kramers, star_neg, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I] <;> module

/-- Amplituda skoku po C jest ujemnym sprzężeniem, także dla członu r. -/
theorem C_mixed (r : ℝ) (a : Fin 3) (v w : DiracSpinor) :
    mixedCoeff r a (chargeConj v) (chargeConj w) = -star (mixedCoeff r a v w) := by
  rw [mixedCoeff, C_hop, inner_neg_right, C_inner, mixedCoeff]

variable [∀ a, NeZero (n a)]

theorem C_Hamiltonian (m r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonH m r (-q) A (C D) = -C (diracWilsonH m r q A D) :=
  funext fun x => diracWilsonH_chargeConj m r q A D x

theorem C_linkCoeff (r : ℝ) (D : DiracField n) (a : Fin 3) (x : Sites n) :
    linkCoeff r (C D) a x = -star (linkCoeff r D a x) := by
  rw [← mixedCoeff_same, ← mixedCoeff_same]
  exact C_mixed r a _ _

/-- Dwa znaki minus (antyunitarność i antykomutacja) kasują się w prądzie. -/
theorem C_current (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracWilsonCurrent r (-q) A (C D) = diracWilsonCurrent r q A D := by
  funext a x
  apply neg_injective
  rw [← linkCoeff_current_identity, ← linkCoeff_current_identity, C_linkCoeff]
  have h : gridLink (-q) A a x = star (gridLink q A a x) := by
    rw [gridLink, neg_mul, phase_neg, gridLink]
  rw [h, star_star]
  have he (z w : ℂ) : -Complex.I * z * -star w = star (-Complex.I * star z * w) := by
    rw [star_mul', star_mul', star_star, star_neg, show star Complex.I = -Complex.I by simp]
    ring
  rw [he, Complex.star_def, Complex.conj_re]

theorem C_Dirac_current (q : ℝ) (A : LinkArray n) (D : DiracField n) :
    diracCurrent (-q) A (C D) = diracCurrent q A D := by
  funext a x
  simpa [diracWilsonCurrent, wilsonLinkCurrent] using
    congrFun (congrFun (C_current 0 q A D) a) x

theorem C_Wilson_current (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    wilsonLinkCurrent r (-q) A (C D) = wilsonLinkCurrent r q A D := by
  funext a x
  have h := congrFun (congrFun (C_current r q A D) a) x
  rw [diracWilsonCurrent, diracWilsonCurrent, C_Dirac_current] at h
  exact add_left_cancel h

theorem C_charge_current (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    twoSpeciesCurrent r q A D (C D) = 0 := by
  funext a x
  rw [twoSpeciesCurrent, C_current, sub_self]
  rfl

theorem C_JR_currents (hu : normSq u = 1) (r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    jrNumberCurrent r (embed u q A) (join u (C D) D) =
      (2 : ℝ) • diracWilsonCurrent r q A D ∧
    jrCurrent (blochHiggs u) r (embed u q A) (join u (C D) D) = 0 ∧
    jrChargeCurrent u r q (embed u q A) (join u (C D) D) = 0 := by
  rw [jrNumber_join hu, jrAxis_join hu, jrCharge_twoSpecies hu, C_charge_current,
    C_current, sub_self, smul_zero, two_smul ℝ]
  exact ⟨rfl, rfl, rfl⟩

theorem C_gauss (q : ℝ) (D : DiracField n) (E : LinkArray n) :
    twoSpeciesGauss q D (C D) E = divergence E := by
  funext x
  rw [twoSpeciesGauss, C_density, sub_self, mul_zero, sub_zero]

theorem C_energy (m r q : ℝ) (A : LinkArray n) (D : DiracField n) :
    matterEnergy m r (-q) A (C D) = -matterEnergy m r q A D := by
  rw [matterEnergy, matterEnergy, C_Hamiltonian, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.neg_apply, inner_neg_right, C, C, C_inner, Complex.neg_re, Complex.star_def, Complex.conj_re]

theorem C_total_energy (m r q : ℝ) (A E : LinkArray n) (D : DiracField n) :
    twoSpeciesTotalEnergy m r q D (C D) A E = emEnergy A E := by
  rw [twoSpeciesTotalEnergy, C_energy, add_neg_cancel_right]

end SeedCore.V5.CPTest

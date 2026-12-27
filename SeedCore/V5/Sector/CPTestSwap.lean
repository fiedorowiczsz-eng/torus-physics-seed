import SeedCore.V5.Sector.CPTestCounter

/-!
# Dlaczego zamiana gałęzi z C nie jest symetrią całego Hamiltonianu

Na ogólnych danych (D,P) ↦ (C P,C D) odwraca różnicę prądów, zachowując A i E.
Zamiana rozwiązuje równanie spinowe, lecz w równaniu elektrycznym wymaga
zerowego źródła. Nie mylimy tej operacji z zamianą gatunków i zmianą
znaku A,E, dostępną niezależnie w SEED.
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
open SeedCore.L5_EmbeddedJRMaxwell
open SeedCore.L5_DiscreteIntegrator (diracWilsonH_add diracWilsonH_smul)

variable {n : Fin 3 → ℕ}

def exchange (s : State2 n) : State2 n := ((C s.1.2,C s.1.1),s.2)

theorem exchange_twice (s : State2 n) : exchange (exchange s) = s := by
  simp only [exchange,C_twice]

theorem exchange_fixed (s : State2 n) : exchange s = s ↔ s.1.2 = C s.1.1 := by
  constructor
  · intro h
    exact (congrArg (fun z => z.1.2) h).symm
  · intro h
    refine Prod.ext (Prod.ext ?_ h.symm) rfl
    change C s.1.2 = s.1.1
    rw [h,C_twice]

variable [∀ a, NeZero (n a)]

theorem exchange_current (r q : ℝ) (A : LinkArray n) (D P : DiracField n) :
    twoSpeciesCurrent r q A (C P) (C D) = -twoSpeciesCurrent r q A D P := by
  have hp := C_current r (-q) A P
  rw [neg_neg] at hp
  funext a x
  simp only [twoSpeciesCurrent,hp,C_current,Pi.neg_apply,neg_sub]

theorem exchange_energy (m r q : ℝ) (D P : DiracField n) (A E : LinkArray n) :
    twoSpeciesTotalEnergy m r q (C P) (C D) A E + twoSpeciesTotalEnergy m r q D P A E =
      2 * emEnergy A E := by
  have hp := C_energy m r (-q) A P
  rw [neg_neg] at hp
  rw [twoSpeciesTotalEnergy,twoSpeciesTotalEnergy,hp,C_energy]
  ring

theorem spin_components_at {m r q : ℝ} {A : ℝ → LinkArray n} {X : ℝ → DiracField n}
    (hs : SpinSol m r q A X) (t : ℝ) (x : Sites n) :
    SpinDeriv (fun s => X s x) ((-Complex.I) • diracWilsonH m r q (A t) (X t) x) t :=
  SpinDeriv.iff_vector.mpr (hasDerivAt_pi.mp (hs t) x)

theorem exchange_iff {m r q : ℝ} {D P : ℝ → DiracField n} {A E : ℝ → LinkArray n}
    (h : DiracMaxwellTwoSpecies m r q D P A E) :
    DiracMaxwellTwoSpecies m r q (fun t => C (P t)) (fun t => C (D t)) A E ↔
      ∀ t a x, q * twoSpeciesCurrent r q (A t) (D t) (P t) a x = 0 := by
  constructor
  · intro hs t a x
    have he := (h.2.2.2 t a x).unique (hs.2.2.2 t a x)
    rw [exchange_current,Pi.neg_apply,Pi.neg_apply,mul_neg] at he
    linarith
  · intro hj
    obtain ⟨hd,hp⟩ := spinSol_of_twoSpecies h
    have hm := C_spinSol hp
    rw [neg_neg] at hm
    refine ⟨spin_components_at hm,spin_components_at (C_spinSol hd),h.2.2.1,fun t a x => ?_⟩
    refine (h.2.2.2 t a x).congr_deriv ?_
    rw [exchange_current,Pi.neg_apply,Pi.neg_apply,mul_neg,hj t a x,neg_zero]

/-- Brak komutacji z przepływem już na neutralnych danych z dwiema
obsadzonymi gałęziami, dla dowolnej masy i parametru Wilsona. -/
theorem exchange_not_symmetry (m r : ℝ) {q : ℝ} (hq : q ≠ 0) :
    ∃ z : ℝ → State2 n, TwoFlow m r q z ∧
      twoSpeciesGauss q (z 0).1.1 (z 0).1.2 (z 0).2.2 = 0 ∧
      (∀ x, diracDensity ((z 0).1.1 x) = 1 ∧ diracDensity ((z 0).1.2 x) = 1) ∧
      ¬TwoFlow m r q (fun t => exchange (z t)) := by
  let D : DiracField n := fun _ => ((1,0),0)
  let P : DiracField n := fun _ => (0,(1,0))
  obtain ⟨z,h₀,hd⟩ := (twoSpecies_global_well_posed m r q D P 0 0).exists
  refine ⟨z,hd,?_,?_,?_⟩
  · rw [h₀]
    funext x
    simp [twoSpeciesGauss,divergence,diff,D,P,diracDensity,normSq]
  · rw [h₀]
    simp [D,P,diracDensity,normSq]
  · intro h
    have hj := (exchange_iff hd).mp h 0 2 0
    have he : twoSpeciesCurrent r q 0 D P 2 0 = 2 := by
      norm_num [D,P,twoSpeciesCurrent,diracWilsonCurrent,diracCurrent,chiralLinkCurrent,
        wilsonLinkCurrent,gridLink_zero,pairInner,pauli,linearStep]
    rw [h₀,he] at hj
    exact mul_ne_zero hq (by norm_num) hj

/-- Złożenie C z translacją, parzystością lub inną prawdziwą symetrią
nie naprawia znaku prądu. Jeśli wymiana pokrywa się na całej trajektorii
z rozwiązaniem, to prąd elektryczny znika na każdym łączu. -/
theorem matched_exchange {m r q : ℝ} {z : ℝ → State2 n} (h : TwoFlow m r q z)
    {T : State2 n → State2 n} (ht : TwoFlow m r q (fun t => T (z t)))
    (he : ∀ t, exchange (z t) = T (z t)) :
    ∀ t a x, q * twoSpeciesCurrent r q (z t).2.1 (z t).1.1 (z t).1.2 a x = 0 := by
  have hd : TwoFlow m r q (fun t => exchange (z t)) := by
    rw [show (fun t => exchange (z t)) = (fun t => T (z t)) from funext he]
    exact ht
  exact (exchange_iff h).mp hd

theorem free_fields {A E : ℝ → LinkArray n}
    (hA : ∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t)
    (hE : ∀ t a x, HasDerivAt (fun s => E s a x) (magnetic (A t) a x) t) :
    DiracMaxwellTwoSpecies 0 0 0 (fun _ => 0) (fun _ => 0) A E := by
  have hz (p : ℝ) : SpinSol 0 0 p A (fun _ => 0) := by
    intro s
    rw [dw_zero_input,smul_zero]
    exact hasDerivAt_const _ _
  refine ⟨spin_components_at (hz 0),spin_components_at (hz (-0)),hA,fun t a x => ?_⟩
  simpa only [zero_mul,sub_zero] using hE t a x

theorem matched_no_excitation {m r q : ℝ} {z : ℝ → State2 n} (h : TwoFlow m r q z)
    {T : State2 n → State2 n} (ht : TwoFlow m r q (fun t => T (z t)))
    (he : ∀ t, exchange (z t) = T (z t))
    (hE : (z 0).2.2 = 0) (hB : ∀ a b x, flux (z 0).2.1 a b x = 0) (t : ℝ) :
    (z t).2.2 = 0 ∧ (z t).2.1 = (z 0).2.1 ∧ ∀ a b x, flux (z t).2.1 a b x = 0 := by
  have hj := matched_exchange h ht he
  have hv := free_fields (A := fun s => (z s).2.1) (E := fun s => (z s).2.2)
    h.2.2.1 (fun s a x => by simpa only [hj s a x,sub_zero] using h.2.2.2 s a x)
  exact C_no_excitation hv (by funext x; simp [C,chargeConj,kramersAntipode]; rfl) hE hB t

end SeedCore.V5.CPTest

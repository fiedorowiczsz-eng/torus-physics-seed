import SeedCore.V5.Charge.ChargeCLocalUnique
import SeedCore.V5.Charge.ChargeCPartners
import SeedCore.L5_DiracMaxwellTwoSpecies

/-!
# Przeszkoda na jednej orbicie pełnych danych

Na wejściu jest rzeczywisty typ State2 z SEED w kolejności D,P,A,E.
Na wyjściu jest całe World z Product, bez ograniczeń na pędy, Higgs
i łącza w obrazie. Wystarczą abelowy Gauss w jednym stanie i zgodność
z jednym stałym parametrem. Nie zakładamy lokalności włożenia, żadnej
regularności ani rozdzielności pól. Działania cechowania są standardowe.
-/

set_option autoImplicit false
noncomputable section

namespace SeedCore.V5.ChargeC

open SeedCore.L0_Seed SeedCore.L0_SpinorLorentz
open SeedCore.Bridges.Condense_SEEDFields_FourierSpin_Bridge
open SeedCore.L3_LatticeNonAbelian
open SeedCore.L4_DiracMaxwellBridge SeedCore.L4_DiracWilsonMaxwell
open SeedCore.L5_SpinMagneticAndNoether (IsSU2Mat)
open SeedCore.L5_BlochHiggsJackiwRebbi
open SeedCore.L5_GeorgiGlashowSpectrum (IsSu2Alg)
open SeedCore.L5_HopfEmbedding SeedCore.L5_JRChiralReduction SeedCore.L5_JRCurrent
open Matrix
open SeedCore.V5.B1YM
open SeedCore.V5.Product
open SeedCore.V5.B1Restrict (spinPair jrEnergy_spin_derivative)
open SeedCore.L5_DiracMaxwellTwoSpecies
open SeedCore.L4_DiracWilsonConservation (emEnergy_gauge_invariant)

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

def phaseState (q : ℝ) (χ : Sites n → ℝ) (s : State2 n) : State2 n :=
  ((gaugeSpinor q χ s.1.1,gaugeSpinor (-q) χ s.1.2),gaugeLinks χ s.2.1,s.2.2)

def phaseWorld (d : Model ι) (χ : Sites n → ℝ) (s : World n ι) : World n ι :=
  ((s.1.1,gaugeLinks χ s.1.2.1,localFields (localPhase d) χ s.1.2.2),s.2)

theorem constant_links (A : LinkArray n) (t : ℝ) : gaugeLinks (fun _ => t) A = A := by
  funext a z
  simp [gaugeLinks]

theorem half_turn {q : ℝ} (hq : q ≠ 0) (s : State2 n) :
    phaseState q (fun _ => Real.pi / q) s = (-s.1,s.2) := by
  have hp : phase q (Real.pi / q) = -1 := by
    simp [phase,mul_div_cancel₀ _ hq,fourierPhase_eq,rot]
  have hn : phase (-q) (Real.pi / q) = -1 := by rw [phase_negate,hp,star_neg,star_one]
  rw [phaseState,constant_links]
  refine Prod.ext (Prod.ext (funext fun z => ?_) (funext fun z => ?_)) rfl
  · exact (congrArg (fun c : ℂ => c • s.1.1 z) hp).trans (neg_one_smul ℂ _)
  · exact (congrArg (fun c : ℂ => c • s.1.2 z) hn).trans (neg_one_smul ℂ _)

omit [∀ a, NeZero (n a)] in
theorem pair_neg_ne {s : State2 n} (hn : s.1 ≠ 0) : (-s.1,s.2) ≠ s := by
  intro he
  have hx : -s.1 = s.1 := congrArg Prod.fst he
  have hz : (2 : ℂ) • s.1 = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hx.symm
  exact hn ((smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).mp hz)

variable [Fintype ι] {d : Model ι} {q : ℝ}

theorem phaseWorld_energy (d : Model ι) (χ : Sites n → ℝ) (s : World n ι) :
    Product.energy d (phaseWorld d χ s) = Product.energy d s := by
  obtain ⟨⟨⟨U,Φ⟩,A,Ψ⟩,p,E⟩ := s
  rw [Product.energy,Product.energy,phaseWorld]
  simp only [local_phase_energy,emEnergy_gauge_invariant]

/-- Gdy stała faza porusza dopuszczalny stan, faktycznie są w nim
obsadzone dwa smaki niosące ładunki przeciwnych znaków. -/
theorem orbit_partner {w : World n ι} (hg : ∀ z, gaussR d w z = 0) {t : ℝ}
    (hne : phaseWorld d (fun _ => t) w ≠ w) :
    ∃ i j, d.Q i * d.Q j < 0 ∧ w.1.2.2 i ≠ 0 ∧ w.1.2.2 j ≠ 0 := by
  by_contra hn
  have he : localFields (localPhase d) (fun _ => t) w.1.2.2 = w.1.2.2 := by
    funext i z
    by_cases hq : d.Q i = 0
    · simp [localFields,siteMap,localPhase,hq,phase_zero]
    by_cases hx : w.1.2.2 i = 0
    · simp [localFields,siteMap,localPhase,hx]
    obtain ⟨j,hj,hz⟩ := occupied_partner hg hq hx
    exact (hn ⟨i,j,hj,hx,hz⟩).elim
  exact hne (by rw [phaseWorld,constant_links,he])

theorem state_pair_required {F : State2 n → World n ι} {s : State2 n}
    (hq : q ≠ 0) (hg : ∀ z, gaussR d (F s) z = 0)
    (he : F (phaseState q (fun _ => Real.pi / q) s) =
      phaseWorld d (fun _ => Real.pi / q) (F s))
    (hf : F (-s.1,s.2) ≠ F s) :
    ∃ i j, d.Q i * d.Q j < 0 ∧ (F s).1.2.2 i ≠ 0 ∧ (F s).1.2.2 j ≠ 0 := by
  rw [half_turn hq] at he
  exact orbit_partner hg (t := Real.pi / q) (he ▸ hf)

/-- Pojedynczy smak wymusza utożsamienie danych różniących się znakiem.
Nie zakładamy nawet, że obraz zachowuje pole elektryczne wejścia. -/
theorem single_collapses_sign {c : Model Unit} {F : State2 n → World n Unit} {s : State2 n}
    (hq : q ≠ 0) (hg : ∀ z, gaussR c (F s) z = 0)
    (he : F (phaseState q (fun _ => Real.pi / q) s) =
      phaseWorld c (fun _ => Real.pi / q) (F s)) : F (-s.1,s.2) = F s := by
  by_contra hn
  obtain ⟨i,j,hi,_⟩ := state_pair_required hq hg he hn
  exact (mul_self_nonneg (c.Q ())).not_gt hi

/-- Wierne włożenie danych konfiguracyjnych i pędów bez warunku
zgodności prądów lub ewolucji. -/
structure StateCode (d : Model ι) (q : ℝ) (F : State2 n → World n ι) : Prop where
  faithful : Function.Injective F
  gauge : ∀ (χ : Sites n → ℝ) s, F (phaseState q χ s) = phaseWorld d χ (F s)
  law : ∀ s, Law d (F s) ↔ twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0

theorem StateCode.opposite {F : State2 n → World n ι} (h : StateCode d q F) (hq : q ≠ 0) :
    ∃ i j, d.Q i * d.Q j < 0 := by
  let s : State2 n := (((fun _ => ((1,0),0)),(fun _ => ((1,0),0))),0,0)
  have hg : twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0 := by
    funext z
    simp [s,twoSpeciesGauss,divergence,diff]
  have hn : s.1 ≠ 0 := by
    intro he
    have hh := congrArg (fun p : DiracField n × DiracField n => (p.1 0).1.1) he
    exact one_ne_zero (show (1 : ℂ) = 0 from hh)
  obtain ⟨i,j,hij,_⟩ := state_pair_required hq ((h.law s).mpr hg).2
    (h.gauge _ s) (h.faithful.ne (pair_neg_ne hn))
  exact ⟨i,j,hij⟩

end SeedCore.V5.ChargeC

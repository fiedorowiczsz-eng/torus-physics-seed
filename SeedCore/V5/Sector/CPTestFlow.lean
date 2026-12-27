import SeedCore.V5.Sector.CPTestCharge
import SeedCore.L5_EmbeddedJRMaxwell

/-!
# Para sprzężona jest niezmiennicza w dynamice L5 z gY = 0

Dla identycznego potencjału zewnętrznego jedyność równania spinowego wynika
z zachowania normy różnicy. Zapewnia to zachowanie relacji P = C D od samej
chwili początkowej, także w sprzężonym problemie dwóch gatunków.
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

theorem C_deriv {D : ℝ → DiracField n} {v : DiracField n} {t : ℝ}
    (h : HasDerivAt D v t) : HasDerivAt (fun s => C (D s)) (C v) t := by
  apply hasDerivAt_pi.mpr
  intro x
  have d := SpinDeriv.iff_vector.mpr (hasDerivAt_pi.mp h x)
  apply SpinDeriv.iff_vector.mp
  exact ⟨d.2.2.2.star.neg, d.2.2.1.star, d.2.1.star.neg.neg, d.1.star.neg⟩

variable [∀ a, NeZero (n a)]

/-- Równanie pojedynczej gałęzi w dowolnej tej samej historii łączy. -/
def SpinSol (m r q : ℝ) (A : ℝ → LinkArray n) (D : ℝ → DiracField n) : Prop :=
  ∀ t, HasDerivAt D ((-Complex.I) • diracWilsonH m r q (A t) (D t)) t

theorem C_spinSol {m r q : ℝ} {D : ℝ → DiracField n} {A : ℝ → LinkArray n}
    (h : SpinSol m r q A D) : SpinSol m r (-q) A (fun s => C (D s)) := by
  intro t
  rw [C_Hamiltonian]
  refine (C_deriv (h t)).congr_deriv ?_
  funext x
  simp only [C, Pi.smul_apply, Pi.neg_apply, C_smul]
  simp

theorem spinSol_unique {m r q : ℝ} {D P : ℝ → DiracField n} {A : ℝ → LinkArray n}
    (hd : SpinSol m r q A D) (hp : SpinSol m r q A P) (h₀ : D 0 = P 0) : D = P := by
  let F : ℝ → DiracField n := fun s => D s - P s
  have h (t : ℝ) : HasDerivAt (fun s => ∑ x, diracDensity (F s x)) 0 t := by
    apply chiral_scaled_rate m r 0 q 1 (A t)
    rw [chiralDW_zero, one_smul]
    refine ((hd t).sub (hp t)).congr_deriv ?_
    dsimp only [F]
    rw [sub_eq_add_neg (D t), ← neg_one_smul ℂ (P t), diracWilsonH_add, diracWilsonH_smul,
      neg_one_smul, ← sub_eq_add_neg, smul_sub]
  funext t
  have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  have hz : F 0 = 0 := sub_eq_zero.mpr h₀
  rw [hz] at he
  have hb := field_bound (F t)
  rw [he] at hb
  simp [diracDensity, normSq] at hb
  exact sub_eq_zero.mp hb

variable {m r q : ℝ} {D P : ℝ → DiracField n} {A E : ℝ → LinkArray n}

theorem spinSol_of_twoSpecies (h : DiracMaxwellTwoSpecies m r q D P A E) :
    SpinSol m r q A D ∧ SpinSol m r (-q) A P :=
  ⟨fun t => hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (h.1 t x),
   fun t => hasDerivAt_pi.mpr fun x => SpinDeriv.iff_vector.mp (h.2.1 t x)⟩

theorem C_from_initial (h : DiracMaxwellTwoSpecies m r q D P A E) (h₀ : P 0 = C (D 0)) :
    ∀ t, P t = C (D t) := by
  obtain ⟨hd,hp⟩ := spinSol_of_twoSpecies h
  exact congrFun (spinSol_unique hp (C_spinSol hd) h₀)

theorem C_free_Maxwell (h : DiracMaxwellTwoSpecies m r q D P A E) (h₀ : P 0 = C (D 0))
    (t : ℝ) :
    twoSpeciesCurrent r q (A t) (D t) (P t) = 0 ∧
    (∀ a x, HasDerivAt (fun s => E s a x) (magnetic (A t) a x) t) ∧
    emEnergy (A t) (E t) = emEnergy (A 0) (E 0) := by
  have hj : twoSpeciesCurrent r q (A t) (D t) (P t) = 0 := by
    rw [C_from_initial h h₀ t, C_charge_current]
  refine ⟨hj,fun a x => ?_,?_⟩
  · simpa only [hj, Pi.zero_apply, mul_zero, sub_zero] using h.2.2.2 t a x
  · have he := twoSpecies_totalEnergy_conserved m r q D P A E h t 0
    rwa [C_from_initial h h₀ t, h₀, C_total_energy, C_total_energy] at he

/-- Nie potrzeba A(0)=0. Zerowe E i dowolne płaskie A pozostają stałe. -/
theorem C_no_excitation (h : DiracMaxwellTwoSpecies m r q D P A E) (h₀ : P 0 = C (D 0))
    (he : E 0 = 0) (hb : ∀ a b x, flux (A 0) a b x = 0) (t : ℝ) :
    E t = 0 ∧ A t = A 0 ∧ ∀ a b x, flux (A t) a b x = 0 := by
  have hz (s : ℝ) : E s = 0 := by
    have hu := (C_free_Maxwell h h₀ s).2.2
    have h₁ : emEnergy (A 0) (E 0) = 0 := by simp [emEnergy, he, hb]
    rw [h₁, emEnergy] at hu
    have h₂ : 0 ≤ ∑ x : Sites n, (flux (A s) 0 1 x ^ 2 + flux (A s) 0 2 x ^ 2 +
        flux (A s) 1 2 x ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
    have hn (a : Fin 3) : 0 ≤ ∑ x, E s a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h₃ : (∑ a, ∑ x, E s a x ^ 2) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun a _ => hn a)
    funext a x
    have h₄ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp h₃ a (Finset.mem_univ _)
    have h₅ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (E s a i)).mp h₄ x
      (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp h₅
  have ha : A t = A 0 := by
    funext a x
    have hd (s : ℝ) : HasDerivAt (fun v => A v a x) 0 s := by
      simpa only [hz s, Pi.zero_apply, neg_zero] using h.2.2.1 s a x
    exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
  exact ⟨hz t, ha, ha.symm ▸ hb⟩

end SeedCore.V5.CPTest

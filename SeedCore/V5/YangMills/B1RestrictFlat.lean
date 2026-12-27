import SeedCore.V5.YangMills.B1RestrictHamilton

/-!
# Niezmienność zerowego strumienia

Warunków w jednej chwili dla A i E nie wolno utożsamiać z warunkiem
na całą trajektorię. Dla dowolnego zadanego prądu sprawdzamy ścisłe
kryterium, korzystając z energii pomocniczego układu liniowego.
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

variable {n : Fin 3 → ℕ} [∀ a, NeZero (n a)]

theorem magnetic_neg (A : LinkArray n) : magnetic (-A) = -magnetic A := by
  simpa only [zero_sub, show magnetic (0 : LinkArray n) = 0 by
    funext a x; exact magnetic_zero a x] using magnetic_sub 0 A

theorem magnetic_rate {A : ℝ → LinkArray n} {V : LinkArray n} {t : ℝ}
    (h : ∀ a x, HasDerivAt (fun s => A s a x) (V a x) t) (a : Fin 3) (x : Sites n) :
    HasDerivAt (fun s => magnetic (A s) a x) (magnetic V a x) t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (flux_derivative h a b x).fun_sub (flux_derivative h a b (before b x))

theorem em_zero_electric {A E : LinkArray n} (h : emEnergy A E = 0) : E = 0 := by
  apply (linkPair_self_eq_zero _).mp
  have he : 0 ≤ linkPair E E := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hf := faceSum_nonneg (fun a b x => sq_nonneg (flux A a b x))
  rw [emEnergy_faces] at h
  linarith

/-- Rzeczywista energia pól magnetycznych równania jednorodnego jest stała. -/
theorem free_energy_constant {P Z : ℝ → LinkArray n}
    (hp : ∀ t a x, HasDerivAt (fun s => P s a x) (-Z t a x) t)
    (hz : ∀ t a x, HasDerivAt (fun s => Z s a x) (magnetic (P t) a x) t)
    (t : ℝ) : emEnergy (P t) (Z t) = emEnergy (P 0) (Z 0) := by
  have h (s : ℝ) : HasDerivAt (fun y => emEnergy (P y) (Z y)) 0 s := by
    refine (emEnergy_differential (A := P) (E := Z) (dA := -Z s)
      (dE := magnetic (P s)) (hp s) (hz s)).congr_deriv ?_
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, add_neg_cancel]
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0

/-- Równoważność dla dowolnego prądu, bez warunku jego niezależności
od pozostałych pól. -/
theorem zero_flux_trajectory_iff {A E J : ℝ → LinkArray n}
    (hA : ∀ t a x, HasDerivAt (fun s => A s a x) (-E t a x) t)
    (hE : ∀ t a x, HasDerivAt (fun s => E s a x) (magnetic (A t) a x - J t a x) t) :
    (∀ t, flux (A t) = 0) ↔
      flux (A 0) = 0 ∧ flux (E 0) = 0 ∧ ∀ t, flux (J t) = 0 := by
  let P := fun t => magnetic (A t)
  let Z := fun t => magnetic (E t)
  have hp (t a x) : HasDerivAt (fun s => P s a x) (-Z t a x) t := by
    simpa only [magnetic_neg, Pi.neg_apply] using
      magnetic_rate (A := A) (V := -E t) (hA t) a x
  have hz (t a x) : HasDerivAt (fun s => Z s a x)
      (magnetic (P t) a x - magnetic (J t) a x) t := by
    simpa only [magnetic_sub, Pi.sub_apply] using
      magnetic_rate (A := E) (V := magnetic (A t) - J t) (hE t) a x
  constructor
  · intro hf
    have hP (t) : P t = 0 := (magnetic_eq_zero_iff _).mpr (hf t)
    have hZ (t) : Z t = 0 := by
      funext a x
      have h := hp t a x
      simp only [hP, Pi.zero_apply] at h
      exact neg_eq_zero.mp (h.unique (hasDerivAt_const _ _))
    refine ⟨hf 0, (magnetic_eq_zero_iff _).mp (hZ 0), fun t => ?_⟩
    apply (magnetic_eq_zero_iff _).mp
    funext a x
    have h := hz t a x
    simp only [hZ, hP, Pi.zero_apply, magnetic_zero, zero_sub] at h
    exact neg_eq_zero.mp (h.unique (hasDerivAt_const _ _))
  · rintro ⟨ha, he, hj⟩
    have hP₀ : P 0 = 0 := (magnetic_eq_zero_iff _).mpr ha
    have hZ₀ : Z 0 = 0 := (magnetic_eq_zero_iff _).mpr he
    have hz' (t a x) : HasDerivAt (fun s => Z s a x) (magnetic (P t) a x) t := by
      have h := hz t a x
      simpa only [(magnetic_eq_zero_iff _).mpr (hj t), Pi.zero_apply, sub_zero] using h
    have hZ (t) : Z t = 0 := by
      apply em_zero_electric (A := P t)
      rw [free_energy_constant hp hz', hP₀, hZ₀]
      simp [emEnergy, flux_zero]
    intro t
    apply (magnetic_eq_zero_iff _).mp
    funext a x
    have h (s : ℝ) : HasDerivAt (fun y => P y a x) 0 s := by
      simpa only [hZ, Pi.zero_apply, neg_zero] using hp s a x
    have hh := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
      (fun s => (h s).deriv) t 0
    exact hh.trans (congrFun (congrFun hP₀ a) x)

theorem common_path_iff_initial_and_current {u : SeedPair} (hu : normSq u = 1)
    {m r gY q : ℝ} (hq : q ≠ 0) {Ψ : ℝ → DoubletField n} {A E : ℝ → LinkArray n}
    (hd : embeddedJRMaxwell u m r gY q Ψ A E) :
    hamiltonPath (compactEnergy u m r gY q) Ψ A E ↔
      flux (A 0) = 0 ∧ flux (E 0) = 0 ∧
        ∀ t, flux (jrChargeCurrent u r q (embed u q (A t)) (Ψ t)) = 0 :=
  (simultaneous_iff hu hq hd).trans
    (zero_flux_trajectory_iff (A := A) (E := E)
      (J := fun t => jrChargeCurrent u r q (embed u q (A t)) (Ψ t)) hd.2.1 hd.2.2)

end SeedCore.V5.B1Restrict

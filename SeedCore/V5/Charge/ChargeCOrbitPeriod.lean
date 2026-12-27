import SeedCore.V5.Charge.ChargeCStatePack

/-!
# Ograniczenia z okresu działania na danych State2

Dla s z niezerową materią stały parametr cechowania pozostawia s
dokładnie wtedy, gdy faza q jest jednością. W każdym wiernym obrazie
przypadek ten jest równoważny jedności wszystkich faz obsadzonych
smaków. W szczególności każdy obsadzony ładunek jest całkowitą
wielokrotnością q, bez założeń gładkości lub lokalności.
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

variable {ι : Type} {n : Fin 3 → ℕ} [∀ a, NeZero (n a)] {d : Model ι} {q t : ℝ}

theorem phaseWorld_fixed (d : Model ι) (w : World n ι) (t : ℝ) :
    phaseWorld d (fun _ => t) w = w ↔
      ∀ i, w.1.2.2 i ≠ 0 → phase (d.Q i) t = 1 := by
  constructor
  · intro h i hi
    have he : phase (d.Q i) t • w.1.2.2 i = w.1.2.2 i :=
      congrArg (fun s : World n ι => s.1.2.2 i) h
    exact (smul_left_inj hi).mp (he.trans (one_smul ℂ _).symm)
  · intro h
    have he : localFields (localPhase d) (fun _ => t) w.1.2.2 = w.1.2.2 := by
      funext i z
      by_cases hi : w.1.2.2 i = 0
      · simp [localFields,siteMap,localPhase,hi]
      · simp [localFields,siteMap,localPhase,h i hi]
    rw [phaseWorld,constant_links,he]

theorem phaseState_fixed {s : State2 n} (hs : s.1 ≠ 0) (q t : ℝ) :
    phaseState q (fun _ => t) s = s ↔ phase q t = 1 := by
  have he : phaseState q (fun _ => t) s =
      ((phase q t • s.1.1,phase (-q) t • s.1.2),s.2) := by
    rw [phaseState,constant_links]
    rfl
  rw [he]
  constructor
  · intro h
    by_cases hd : s.1.1 = 0
    · have hp : s.1.2 ≠ 0 := fun e => hs (Prod.ext hd e)
      have hh := congrArg (fun w : State2 n => w.1.2) h
      have hh' : phase (-q) t = 1 :=
        (smul_left_inj hp).mp (hh.trans (one_smul ℂ _).symm)
      rw [phase_negate] at hh'
      have hr := congrArg star hh'
      rwa [star_star,star_one] at hr
    · have hh := congrArg (fun w : State2 n => w.1.1) h
      exact (smul_left_inj hd).mp (hh.trans (one_smul ℂ _).symm)
  · intro h
    rw [phase_negate,h,star_one,one_smul,one_smul]

theorem phase_period (hq : q ≠ 0) : phase q (2 * Real.pi / q) = 1 := by
  simp [phase,mul_div_cancel₀ _ hq,fourierPhase_eq,rot]

theorem period_multiple (hq : q ≠ 0) {a : ℝ} (h : phase a (2 * Real.pi / q) = 1) :
    ∃ k : ℤ, a = (k : ℝ) * q := by
  have hc : Real.cos (a * (2 * Real.pi / q)) = 1 := by
    simpa only [phase,fourierPhase_eq,rot,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.one_re]
      using congrArg Complex.re h
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hc
  refine ⟨k,?_⟩
  have hp := Real.pi_ne_zero
  field_simp at hk
  linarith

variable [Fintype ι] {F : State2 n → World n ι}

theorem StateCode.period (h : StateCode d q F) {s : State2 n} (hs : s.1 ≠ 0) (t : ℝ) :
    (∀ i, (F s).1.2.2 i ≠ 0 → phase (d.Q i) t = 1) ↔ phase q t = 1 := by
  rw [← phaseWorld_fixed d (F s) t,← h.gauge, h.faithful.eq_iff,phaseState_fixed hs]

/-- Tutaj również stan próżniowy na wejściu jest dozwolony. -/
theorem StateCode.multiple (h : StateCode d q F) (hq : q ≠ 0) {s : State2 n}
    {i : ι} (hi : (F s).1.2.2 i ≠ 0) : ∃ k : ℤ, d.Q i = (k : ℝ) * q := by
  apply period_multiple hq
  have he : phaseState q (fun _ => 2 * Real.pi / q) s = s := by
    rw [phaseState,constant_links]
    have hn : phase (-q) (2 * Real.pi / q) = 1 := by rw [phase_negate,phase_period hq,star_one]
    refine Prod.ext (Prod.ext (funext fun z => ?_) (funext fun z => ?_)) rfl
    · exact (congrArg (fun c : ℂ => c • s.1.1 z) (phase_period hq)).trans (one_smul ℂ _)
    · exact (congrArg (fun c : ℂ => c • s.1.2 z) hn).trans (one_smul ℂ _)
  exact (phaseWorld_fixed d (F s) _).mp ((h.gauge _ s).symm.trans (congrArg F he)) i hi

theorem StateCode.charged_pair (h : StateCode d q F) (hq : q ≠ 0) {s : State2 n}
    (hs : s.1 ≠ 0) (hg : twoSpeciesGauss q s.1.1 s.1.2 s.2.2 = 0) :
    ∃ i j, d.Q i * d.Q j < 0 ∧ (F s).1.2.2 i ≠ 0 ∧ (F s).1.2.2 j ≠ 0 :=
  state_pair_required hq ((h.law s).mpr hg).2 (h.gauge _ s) (h.faithful.ne (pair_neg_ne hs))

end SeedCore.V5.ChargeC
